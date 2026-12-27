import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.HoldRun

/-!
  # A call in a function of a reorganization on x86-64

  The function has written the return address to its frame, and the callee starts.

  Checked claims:
  * `HoldRun.enter`: a callee can start behind some stores to the ranges of the function.
  * `HoldCall.back`: the callee returns to the function.
  * `HoldCall.ready`: the callee may use the coins.
  * `HoldCall.start`: it may use the index and the view.
  * `HoldCall.turn`: it may change the coins and some ranges of the function.
  * `HoldCall.call`: a callee that only uses the locks keeps the best chain.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Coins Fresh Given IndexView Separate same_all)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- A callee starts with the registers `q` and the memory `m`. -/
structure HoldCall (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (q : Nat → Word) (m : Memory) : Prop
    extends HoldCore G V C S H f n s t l W c depth e m where
  /-- There is room for the return address. -/
  high : H.sp.toNat + 8 ≤ G.top
  /-- The fixed registers. The stack pointer points to the return address. -/
  regs : HoldRegs G H.sp q
  /-- The return address is canonical. -/
  link : Canonical (readLE m H.sp 8)

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n rs qs : List (Word × Nat)} {s : BestStore} {t pc fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth d e k N : Nat} {q q' : Nat → Word} {g : Flags}
  {m m' : Memory} {post : State → Prop} {out : (Nat → Word) → Memory → Prop}

/-- A callee can start behind some stores to the ranges of the function. -/
theorem HoldRun.enter (h : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (stores : Changes f m m') (regs : HoldRegs G H.sp q')
    (link : Canonical (readLE m' H.sp 8)) : HoldCall G V C S H f n s t l W c depth e q' m' :=
  ⟨HoldCore.stores h.toHoldRun lib coins stores, h.high, regs, link⟩

/-- The callee returns to the function. The state of the memory may be another one. -/
theorem HoldCall.back {f' n' : List (Word × Nat)} {s' : BestStore} {t' : Word}
    {l' : List BlockHeader} {W' : Word → Word} {c' : CoinState} {d : Nat}
    (h : HoldCall G V C S H f n s t l W c depth e q m)
    (core : HoldCore G V C S H f' n' s' t' l' W' c' d k m') (top : q' 4 = q 4 + 8#64)
    (same : Keeps savedGo q' q) (forward : Forward q') :
    HoldRun G V C S H f' n' s' t' l' W' c' d k q' m' :=
  ⟨core, h.high, h.regs.back top same forward⟩

/-- A range of the function is one of its ranges. -/
private theorem covered_left (sub : Covered rs f) {i v : Word} : Covered rs (holdRanges i v f) :=
  fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩

/-- A range of these is in the longer list. -/
private theorem covered_append (sub : Covered rs f) {K : List (Word × Nat)} :
    Covered rs (f ++ K) := fun r mem => by
  obtain ⟨u, one, part⟩ := sub r mem
  exact ⟨u, List.mem_append_left _ one, part⟩

/-- The callee writes the ranges `rs` and reads those of `qs` and the coins. -/
theorem HoldCall.ready (h : HoldCall G V C S H f n s t l W c depth e q m) (sub : Covered rs f)
    (use : Covered qs f) (free : Away (H.sp, 8) rs) (deep : d ≤ depth) (cheap : k ≤ e)
    (separate : Separate rs qs) : Ready G S q m rs (qs ++ s.coins) d k :=
  ready_pool h.now (h.pool.sub fun _ => BestStore.coins_sub) .refl h.link h.high free h.regs.forward
    h.regs.low h.regs.high h.regs.top h.regs.thread (covered_left sub)
    (covered_append (covered_left sub)) (covered_append (covered_left use)) deep cheap separate

/-- The callee uses the BlockChain. It writes the ranges `rs`, and it reads those of `qs` and
some of the storage. -/
theorem HoldCall.start {z : Word × Nat} {ks : List (Word × Nat)}
    (h : HoldCall G V C S H f n s t l W c depth e q m) (args : Covered [z] f)
    (sub : Covered rs (holdRanges H.i H.v [z])) (use : Covered qs (holdRanges H.i H.v [z]))
    (part : ∀ r ∈ ks, r ∈ s.ranges)
    (free : Away (H.sp, 8) rs) (deep : d ≤ depth) (cheap : k ≤ e) (separate : Separate rs qs) :
    Ready G S q m rs (qs ++ ks) d k := by
  have wide {rs : List (Word × Nat)} (sub : Covered rs (holdRanges H.i H.v [z])) :
      Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl | rfl
    · exact ⟨_, .head _, part⟩
    · exact ⟨_, .tail _ (.head _), part⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), part⟩
    · obtain ⟨w, at_, part'⟩ := args _ (.head _)
      exact ⟨w, .tail _ (.tail _ (.tail _ at_)), part.trans part'⟩
  exact ready_pool h.now (h.pool.sub part) .refl h.link h.high free h.regs.forward h.regs.low
    h.regs.high h.regs.top h.regs.thread (wide sub) (covered_append (wide sub))
    (covered_append (wide use)) deep cheap separate

/-- A callee may change the coins and some ranges of the function. -/
theorem HoldCall.turn {out' : (Nat → Word) → Memory → CoinState}
    (h : HoldCall G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (call : Leads G.p G.lib ⟨pc, q, g, m, fs⟩ (Returned G ⟨pc, q, g, m, fs⟩ (rs ++ s.coins) k
      fun q' heap => out q' heap ∧ Coins G.base C S H.b s.coins N m heap (out' q' heap)))
    (sub : Covered rs f) (cheap : k ≤ e)
    (next : ∀ cs k' q' g' heap, k' ≤ N ∧ out q' heap →
      HoldRun G V C S H f n { s with coins := cs } t l W { out' q' heap with count := k' } depth
        (e - k) q' heap →
      Spares f rs m heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨readLE m H.sp 8, q', g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, q, g, m, fs⟩ post := by
  obtain ⟨one, two, three, far⟩ := h.fixed sub
  have inner : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) :=
    fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  refine leads_renew h.now (h.pool.sub fun _ => BestStore.coins_sub)
    (h.pool.sub fun _ => BestStore.others_sub) h.index.far call .refl h.regs.top
    (covered_left sub) (covered_append (covered_left sub)) inner cheap
    fun q' g' heap top same' forward _ now _ spares
      ⟨renew, others, bytes, result, cs, k', le, new, held⟩ frozen => ?_
  rw [h.regs.top]
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) (away : Away r rs) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have quiet : ∀ r ∈ H.kept, Same r m heap := fun r mem =>
    same (List.mem_append_right _ mem) (far r mem)
  obtain ⟨own, far, new'⟩ := renew cs new
  have lock := h.index.lock
  have free := h.index.free
  have first : Same (H.i + 24#64, 24) m heap := same (.head _) one
  have third : Same (H.v, 32) m heap := same (.tail _ (.tail _ (.head _))) three
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have others' := h.index.renew (cs := []) (fun _ mem => nomatch mem) fun _ mem => nomatch mem
  refine next cs k' q' g' heap ⟨le, result⟩ ⟨⟨⟨now, (own.join others).sub fun r mem =>
      List.mem_append.mpr (BestStore.mem_renew.mp mem),
    fun r mem => ?_, h.site, h.off, h.apart, h.clear, same_all h.quiet quiet, h.top,
    h.thread, (best_same others' lib (lock.same first) (same (.tail _ (.head _)) two)
      (fun x hit => third x (part x hit)) ((third.read (by region)).trans free)
        fun r mem => ?_).renew (cs := cs) far fun r mem => ?_⟩, held⟩, h.high,
      h.regs.back top same' forward⟩ (fun r mem => spares r
    (.tail _ (.tail _ (.tail _ (List.mem_append_left _ mem))))) frozen
  · rcases BestStore.mem_renew.mp mem with mem | mem
    · exact (new' r mem).trace fun o one => h.fresh o (BestStore.coins_sub one)
    · exact (h.fresh r (BestStore.others_sub mem)).last (others.held r mem)
  · exact bytes r ((BestStore.mem_renew.mp mem).resolve_left fun mem => nomatch mem)
  · exact (new' r mem).off now.first fun o one => h.index.off o (BestStore.coins_sub one)

/-- A callee that only uses the locks keeps the best chain. -/
theorem HoldCall.call {z : Word × Nat} (h : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (args : Covered [z] f)
    (call : Leads G.p G.lib ⟨pc, q, g, m, fs⟩ (Returned G ⟨pc, q, g, m, fs⟩ rs k out))
    (sub : Covered rs [z, (H.i + 24#64, 24), (H.v, 4)])
    (locks : ∀ q heap, Spares [(H.i + 24#64, 24), (H.v, 4)] rs m heap → out q heap →
      LockAt heap (H.i + 24#64) 0#64 0#64 0#64 ∧ readLE heap H.v 4 = 0#64) (cheap : k ≤ e)
    (next : ∀ q' g' heap, out q' heap → HoldRun G V C S H f n s t l W c depth (e - k) q' heap →
      Spares f [z] m heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨readLE m H.sp 8, q', g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, q, g, m, fs⟩ post := by
  obtain ⟨one, two, three, far⟩ := h.fixed args
  have apart := List.pairwise_cons.mp h.apart
  have apart' := List.pairwise_cons.mp apart.2
  have apart'' := List.pairwise_cons.mp apart'.2
  have first : Apart (H.i + 24#64, 24) (H.i + 56#64, 8) := apart.1 _ (.head _)
  have second : Apart (H.i + 24#64, 24) (H.v, 32) := apart.1 _ (.tail _ (.head _))
  have third : Apart (H.i + 56#64, 8) (H.v, 32) := apart'.1 _ (.head _)
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, at_, part⟩ := sub r mem
    rcases List.mem_cons.mp at_ with rfl | at_
    · obtain ⟨w, at_, part'⟩ := args _ (.head _)
      exact ⟨w, .tail _ (.tail _ (.tail _ at_)), part.trans part'⟩
    · rcases List.mem_cons.mp at_ with rfl | at_
      · exact ⟨_, .head _, part⟩
      · obtain rfl := List.mem_singleton.mp at_
        exact ⟨(H.v, 32), .tail _ (.tail _ (.head _)), part.trans (by region)⟩
  refine leads_keep h.now h.pool call .refl h.regs.top wide (covered_append wide)
    (covered_append fun r mem => ⟨r, mem, .refl⟩) cheap
    fun q' g' heap top same' forward _ now _ spares ⟨pool, bytes, result⟩ frozen => ?_
  rw [h.regs.top]
  have spares' : Spares (holdRanges H.i H.v f ++ H.kept)
      [z, (H.i + 24#64, 24), (H.v, 4)] m heap :=
    fun r mem x hit away => spares r mem x hit (outside_iff.mpr fun r' one other => by
      obtain ⟨r'', two, part⟩ := sub r' one
      exact outside_iff.mp away r'' two (part x other))
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept)
      (away : Away r [z, (H.i + 24#64, 24), (H.v, 4)]) : Same r m heap :=
    fun x hit => spares' r mem x hit (outside_iff.mpr fun u one other => away u one x hit other)
  have near {r : Word × Nat} (mem : r ∈ H.kept) (u : Word × Nat) (at_ : u ∈ holdRanges H.i H.v f) :
      Apart r u := h.clear r mem u at_
  obtain ⟨lock, free⟩ := locks q' heap (fun r mem x hit away => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact spares _ (List.mem_append_left _ (.head _)) x hit away
    · obtain rfl := List.mem_singleton.mp mem
      exact spares (H.v, 32) (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) x
        ((show Part (H.v, 4) (H.v, 32) by region) x hit) away) result
  have off : Apart (H.v + 8#64, 24) z := fun x hit other =>
    three _ (.head _) x ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit) other
  have view : Same (H.v + 8#64, 24) m heap := fun x hit => by
    refine spares' (H.v, 32) (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) x
      ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit)
      (outside_iff.mpr fun u one other => ?_)
    have : Away (H.v + 8#64, 24) [z, (H.i + 24#64, 24), (H.v, 4)] :=
      away_cons off (by region)
    exact this u one x hit other
  refine next q' g' heap result (h.back (HoldCore.next h.toHoldRun lib coins now pool h.apart
      h.clear (fun r mem => same (List.mem_append_right _ mem) ?_) bytes lock
    (same (List.mem_append_left _ (.tail _ (.head _))) (away_cons (two _ (.head _))
      (by region))) view free) top same' forward)
    (fun r mem x hit away => ?_) frozen
  · have at_ := near mem
    exact away_cons (far r mem _ (.head _)) (away_cons (at_ _ (.head _)) (away_cons
      ((at_ _ (.tail _ (.tail _ (.head _)))).mono_right (by region)) away_nil))
  · refine spares' r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) x hit
      (outside_iff.mpr fun u one other => ?_)
    rcases List.mem_cons.mp one with rfl | one
    · exact outside_iff.mp away _ (.head _) other
    · rcases List.mem_cons.mp one with rfl | one
      · exact apart.1 r (.tail _ (.tail _ mem)) x other hit
      · obtain rfl := List.mem_singleton.mp one
        exact apart''.1 r mem x ((show Part (H.v, 4) (H.v, 32) by region) x other) hit

end BtcLean.Impl.ISA.X86.Chain
