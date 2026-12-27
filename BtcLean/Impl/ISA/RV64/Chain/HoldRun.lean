import BtcLean.Impl.ISA.RV64.Chain.CoinLibrary
import BtcLean.Impl.ISA.RV64.Chain.HoldState

/-!
  # The best chain and its coins while a function of a reorganization runs

  Checked claims:
  * `HoldRun.scratch`: the function can write its own ranges.
  * `HoldRun.less`: it can forget some of them.
  * `HoldRun.forget`: it can forget loaded objects.
  * `HoldRun.turn`: a call may change the coins.
  * `HoldRun.call`: a call that only uses the locks keeps the best chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- This is a `HoldState` whose objects for the coins stand for `c`. -/
structure HoldRun (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (q : Nat → Word) (m : Memory) : Prop
    extends HoldState G V S H f n s t l W depth e q m where
  /-- The coins. -/
  coins : C.holds S m H.b s.coins c

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f f' n n' rs : List (Word × Nat)} {s : BestStore} {t pc : Word} {l : List BlockHeader}
  {W : Word → Word} {c c' : CoinState} {depth e e' k N : Nat} {q q' : Nat → Word} {m m' : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop}

/-- The function can write its own ranges. -/
theorem HoldRun.scratch (h : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (stores : Changes f m m') (top : q' 2 = q 2)
    (thread : q' 27 = q 27) : HoldRun G V C S H f n s t l W c depth e q' m' := by
  refine ⟨h.toHoldState.scratch lib stores top thread, coins.same h.coins fun r mem => ?_⟩
  refine h.pool.same (fun u one => ⟨u, ?_, .refl⟩) stores r (BestStore.coins_sub mem)
  exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ one)))

/-- The function can forget some of its ranges. -/
theorem HoldRun.less (h : HoldRun G V C S H f n s t l W c depth e q m) (sub : f'.Sublist f)
    (news : Covered n' n) (le : e' ≤ e) : HoldRun G V C S H f' n' s t l W c depth e' q m :=
  ⟨h.toHoldState.less sub news le, h.coins⟩

/-- The function can forget loaded objects. -/
theorem HoldRun.forget (h : HoldRun G V C S H f n s t l W c depth e q m)
    (coins : CoinLibrary G V C H.b) (chain : c'.chain = c.chain) (stored : c'.stored = c.stored)
    (blocks : ∀ x B k, c'.blocks x B k → c.blocks x B k) (spent : ∀ x B, c'.spent x B → c.spent x B)
    (view : c'.view = c.view ∧ c'.inputs = c.inputs ∨ c'.view = none ∧ c'.inputs = none)
    (ahead : c'.ahead = c.ahead) (count : c'.count = c.count) :
    HoldRun G V C S H f n s t l W c' depth e q m :=
  ⟨h.toHoldState, coins.forget h.coins chain stored blocks spent view ahead count⟩

/-- A call may change the coins and some ranges of the function. -/
theorem HoldRun.turn {out' : (Nat → Word) → Memory → CoinState}
    (h : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ s.coins) k fun q' heap =>
      out q' heap ∧ Coins G C S H.b s.coins N m heap (out' q' heap)))
    (sub : Covered rs f) (cheap : k ≤ e)
    (next : ∀ cs k' q' heap, k' ≤ N ∧ out q' heap →
      HoldRun G V C S H f n { s with coins := cs } t l W { out' q' heap with count := k' } depth
        (e - k) q' heap →
      Spares f rs m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post :=
  h.toHoldState.turn lib call sub cheap
    fun q' heap ⟨result, cs, k', le, fresh, held⟩ state spares frozen =>
      next cs k' q' heap ⟨le, result⟩ ⟨state cs fresh, held⟩ spares frozen

/-- A call that only uses the locks keeps the best chain. The function owns the
range `z` for the arguments. -/
theorem HoldRun.call {z : Word × Nat} (h : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (args : Covered [z] f)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ rs k out))
    (sub : Covered rs [z, (H.i + 24#64, 24), (H.v, 4)])
    (locks : ∀ q heap, Spares [(H.i + 24#64, 24), (H.v, 4)] rs m heap → out q heap →
      LockAt heap (H.i + 24#64) 0#64 0#64 0#64 ∧ readLE heap H.v 4 = 0#64) (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap → HoldRun G V C S H f n s t l W c depth (e - k) q' heap →
      Spares f [z] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post := by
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
  have left {rs : List (Word × Nat)} (sub : Covered rs (holdRanges H.i H.v f)) :
      Covered rs (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, at_, part⟩ := sub r mem
    exact ⟨u, List.mem_append_left _ at_, part⟩
  refine leads_keep h.now h.pool call .refl h.top h.thread wide (left wide)
    (left fun r mem => ⟨r, mem, .refl⟩) cheap
    fun q' heap top thread _ now _ spares ⟨pool, bytes, result⟩ frozen => ?_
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
  have view : Same (H.v + 8#64, 24) m heap := fun x hit => by
    refine spares' (H.v, 32) (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) x
      ((show Part (H.v + 8#64, 24) (H.v, 32) by region) x hit)
      (outside_iff.mpr fun u one other => ?_)
    have this : Away (H.v + 8#64, 24) [z, (H.i + 24#64, 24), (H.v, 4)] :=
      away_cons (fun y one => three z (.head _) y
        ((show Part (H.v + 8#64, 24) (H.v, 32) by region) y one)) (by region)
    exact this u one x hit other
  refine next q' heap result ⟨h.toHoldState.next lib now pool h.apart h.clear
      (fun r mem => same (List.mem_append_right _ mem) ?_) bytes lock
    (same (List.mem_append_left _ (.tail _ (.head _))) (away_cons (two z (.head _)) (by region)))
      view free top thread,
      coins.same h.coins fun r mem => bytes r (BestStore.coins_sub mem)⟩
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

end BtcLean.Impl.ISA.RV64.Chain
