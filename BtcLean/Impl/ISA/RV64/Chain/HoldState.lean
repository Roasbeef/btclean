import BtcLean.Impl.ISA.RV64.Chain.BestIndex
import BtcLean.Impl.ISA.RV64.Chain.Go.BestSite
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse
import BtcLean.Impl.ISA.RV64.Chain.HoldSite

/-!
  # The best chain while a function of a reorganization runs

  The function writes its own ranges, the locks of the index and of the view, and the
  pointer to the set of changed nodes. The storage of the best chain can change its place.

  Checked claims:
  * `mem_ranges`: the first three ranges do not depend on the list.
  * `HoldState.next`: the state behind some steps that leave the best chain alone.
  * `HoldState.scratch`: the function can write its own ranges.
  * `HoldState.less`: it can forget some of them.
  * `HoldState.ready`: a callee can start.
  * `HoldState.start`: a callee can start that uses the index or the view.
  * `HoldState.turn`: a call that changes the coins may move them to new ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The ranges that the function writes itself. Its own ones are in the list `f`. -/
abbrev holdRanges (i v : Word) (f : List (Word × Nat)) : List (Word × Nat) :=
  (i + 24#64, 24) :: (i + 56#64, 8) :: (v, 32) :: f

/-- The ranges of the arguments that a callee may write. -/
abbrev holdArgs (sp : Word) : Word × Nat := (sp + 8#64, 56)

/-- The function is running and owns the ranges `f`. It has allocated those of `n`. The
best chain has the headers `l` and the last node `t`, and the nodes have the status `W`.
The rest may cost `e`. -/
structure HoldState (G : Program) (V : IndexView) (S : Given) (H : HoldSite)
    (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (depth e : Nat) (q : Nat → Word) (m : Memory) : Prop where
  /-- The function is running. -/
  now : Now G S H.entry H.sp depth (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) n e m
  /-- It owns the storage. -/
  pool : Pool G S H.entry H.sp (holdRanges H.i H.v f ++ H.kept) s.ranges m
  /-- The storage is new, or it is a part of the storage at the entry. -/
  fresh : ∀ r ∈ s.ranges, Fresh G H.entry.mem m H.old r
  /-- The index and the view. -/
  site : BestSite G S H.b H.i H.v
  /-- The view is not on the stack. -/
  off : Off G (H.v, 32)
  /-- The ranges do not meet each other. -/
  apart : (holdRanges H.i H.v f).Pairwise Apart
  /-- They do not meet the ranges that the function only reads. -/
  clear : ∀ r ∈ H.kept, Away r (holdRanges H.i H.v f)
  /-- Those have the same bytes as at first. -/
  quiet : ∀ r ∈ H.kept, Same r H.base m
  /-- The stack pointer. -/
  top : q 2 = H.sp
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The contents of the index and of the view. -/
  index : BestIndex G V S m H.i H.v s t l W

variable {G : Program} {V : IndexView} {S : Given} {H : HoldSite}
  {f f' n n' rs qs : List (Word × Nat)} {s : BestStore} {t pc : Word} {l : List BlockHeader}
  {W : Word → Word} {depth d e e' k : Nat} {q q' : Nat → Word} {m m' : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop}

/-- The first three ranges do not depend on the list. -/
theorem mem_ranges {i v : Word} {r : Word × Nat} :
    r ∈ holdRanges i v f ↔ r ∈ holdRanges i v [] ∨ r ∈ f := by
  simp only [holdRanges, List.mem_cons, List.not_mem_nil, or_false, or_assoc]

/-- A range of the function is one of its ranges. -/
private theorem covered_left (sub : Covered rs f) {i v : Word} : Covered rs (holdRanges i v f) :=
  fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩

/-- Fewer ranges of the function. -/
private theorem sublist_left (sub : f'.Sublist f) {i v : Word} :
    (holdRanges i v f').Sublist (holdRanges i v f) := ((sub.cons_cons _).cons_cons _).cons_cons _

/-- A range of these is in the longer list. -/
private theorem covered_append (sub : Covered rs f) {K : List (Word × Nat)} :
    Covered rs (f ++ K) := fun r mem => by
  obtain ⟨u, one, part⟩ := sub r mem
  exact ⟨u, List.mem_append_left _ one, part⟩

/-- The three ranges of the BlockChain do not meet the other ones. -/
theorem HoldState.fixed (h : HoldState G V S H f n s t l W depth e q m) (sub : Covered rs f) :
    Away (H.i + 24#64, 24) rs ∧ Away (H.i + 56#64, 8) rs ∧ Away (H.v, 32) rs ∧
      ∀ r ∈ H.kept, Away r rs := by
  have one := List.pairwise_cons.mp h.apart
  have two := List.pairwise_cons.mp one.2
  have three := List.pairwise_cons.mp two.2
  have far {r : Word × Nat} (away : ∀ u ∈ f, Apart r u) : Away r rs := fun u mem x hit other => by
    obtain ⟨w, at_, part⟩ := sub u mem
    exact away w at_ x hit (part x other)
  exact ⟨far fun u mem => one.1 u (.tail _ (.tail _ mem)), far fun u mem => two.1 u (.tail _ mem),
    far three.1, fun r mem => far fun u one => h.clear r mem u (.tail _ (.tail _ (.tail _ one)))⟩

/-- The state behind steps that leave the best chain alone. -/
theorem HoldState.next (h : HoldState G V S H f n s t l W depth e q m) (lib : IndexLibrary G V)
    (now : Now G S H.entry H.sp depth (holdRanges H.i H.v f') (holdRanges H.i H.v f' ++ H.kept)
      n' e' m')
    (pool : Pool G S H.entry H.sp (holdRanges H.i H.v f' ++ H.kept) s.ranges m')
    (apart : (holdRanges H.i H.v f').Pairwise Apart)
    (clear : ∀ r ∈ H.kept, Away r (holdRanges H.i H.v f')) (kept : ∀ r ∈ H.kept, Same r m m')
    (bytes : ∀ r ∈ s.ranges, Same r m m') (lock : LockAt m' (H.i + 24#64) 0#64 0#64 0#64)
    (two : Same (H.i + 56#64, 8) m m') (three : Same (H.v + 8#64, 24) m m')
    (free : readLE m' H.v 4 = 0#64) (top : q' 2 = H.sp) (thread : q' 27 = G.thread) :
    HoldState G V S H f' n' s t l W depth e' q' m' where
  now := now
  pool := pool
  fresh r mem := (h.fresh r mem).last (pool.held r mem)
  site := h.site
  off := h.off
  apart := apart
  clear := clear
  quiet := same_all h.quiet kept
  top := top
  thread := thread
  index := h.index.same lib lock two three free bytes

/-- The function can write its own ranges. -/
theorem HoldState.scratch (h : HoldState G V S H f n s t l W depth e q m) (lib : IndexLibrary G V)
    (stores : Changes f m m') (top : q' 2 = q 2) (thread : q' 27 = q 27) :
    HoldState G V S H f n s t l W depth e q' m' := by
  have sub : Covered f f := fun r mem => ⟨r, mem, .refl⟩
  obtain ⟨one, two, three, far⟩ := h.fixed sub
  have wide : Changes (holdRanges H.i H.v f) m m' :=
    stores.mono fun _ mem => .tail _ (.tail _ (.tail _ mem))
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  exact h.next lib (h.now.stores wide) (h.pool.stores h.now.able wide) h.apart h.clear
    (fun r mem => same_off stores (far r mem))
    (h.pool.same (covered_append (covered_left sub)) stores)
    (h.index.lock.same (same_off stores one)) (same_off stores two)
    (fun x hit => same_off stores three x (part x hit))
    (((same_off stores three).read (by region)).trans h.index.free) (top.trans h.top)
    (thread.trans h.thread)

/-- The function can forget some of its ranges. -/
theorem HoldState.less (h : HoldState G V S H f n s t l W depth e q m) (sub : f'.Sublist f)
    (news : Covered n' n) (le : e' ≤ e) : HoldState G V S H f' n' s t l W depth e' q m where
  now := h.now.less (fun r mem => ⟨r, (sublist_left sub).subset mem, .refl⟩)
    (fun r mem => ⟨r, ((sublist_left sub).append_right _).subset mem, .refl⟩) news le_rfl le
  pool := h.pool.less fun r mem => ⟨r, ((sublist_left sub).append_right _).subset mem, .refl⟩
  fresh := h.fresh
  site := h.site
  off := h.off
  apart := h.apart.sublist (sublist_left sub)
  clear r mem u one := h.clear r mem u ((sublist_left sub).subset one)
  quiet := h.quiet
  top := h.top
  thread := h.thread
  index := h.index

/-- A callee can start. It writes the ranges `rs` and reads those of `qs` and the coins. -/
theorem HoldState.ready (h : HoldState G V S H f n s t l W depth e q m)
    (link : (q 1).toNat % 2 = 0) (sub : Covered rs f) (use : Covered qs f) (deep : d ≤ depth)
    (cheap : k ≤ e) (separate : Separate rs qs) : Ready G S q m rs (qs ++ s.coins) d k :=
  h.now.ready_pool (h.pool.sub fun _ => BestStore.coins_sub) .refl link h.top h.thread
    (covered_left sub) (covered_append (covered_left sub)) (covered_append (covered_left use)) deep
    cheap separate

/-- A callee can start that uses the BlockChain. It writes the ranges `rs`, and it reads those
of `qs` and some of the storage. The function owns the range `z` for the arguments. -/
theorem HoldState.start {z : Word × Nat} {ks : List (Word × Nat)}
    (h : HoldState G V S H f n s t l W depth e q m) (link : (q 1).toNat % 2 = 0)
    (args : Covered [z] f) (sub : Covered rs (holdRanges H.i H.v [z]))
    (use : Covered qs (holdRanges H.i H.v [z])) (part : ∀ r ∈ ks, r ∈ s.ranges)
    (deep : d ≤ depth) (cheap : k ≤ e) (separate : Separate rs qs) :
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
  exact h.now.ready_pool (h.pool.sub part) .refl link h.top h.thread (wide sub)
    (covered_append (wide sub)) (covered_append (wide use)) deep cheap separate

/-- A call changes the coins and some ranges of the function. -/
theorem HoldState.turn (h : HoldState G V S H f n s t l W depth e q m) (lib : IndexLibrary G V)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ s.coins) k out))
    (sub : Covered rs f) (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap →
      (∀ cs, (∀ r ∈ cs, Fresh G m heap s.coins r) →
        HoldState G V S H f n { s with coins := cs } t l W depth (e - k) q' heap) →
      Spares f rs m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post := by
  obtain ⟨one, two, three, far⟩ := h.fixed sub
  have inner : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) :=
    fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  refine leads_renew h.now (h.pool.sub fun _ => BestStore.coins_sub)
    (h.pool.sub fun _ => BestStore.others_sub) h.index.far call .refl h.top h.thread
    (covered_left sub) (covered_append (covered_left sub)) inner cheap
    fun q' heap top thread _ now _ spares ⟨renew, others, bytes, result⟩ frozen => ?_
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) (away : Away r rs) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have quiet : ∀ r ∈ H.kept, Same r m heap := fun r mem =>
    same (List.mem_append_right _ mem) (far r mem)
  refine next q' heap result (fun cs new => ?_) (fun r mem => spares r
    (.tail _ (.tail _ (.tail _ (List.mem_append_left _ mem))))) frozen
  obtain ⟨own, far, new⟩ := renew cs new
  have lock := h.index.lock
  have free := h.index.free
  have first : Same (H.i + 24#64, 24) m heap := same (.head _) one
  have third : Same (H.v, 32) m heap := same (.tail _ (.tail _ (.head _))) three
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have others' := h.index.renew (cs := []) (fun _ mem => nomatch mem) fun _ mem => nomatch mem
  refine ⟨now, (own.join others).sub fun r mem => List.mem_append.mpr (BestStore.mem_renew.mp mem),
    fun r mem => ?_, h.site, h.off, h.apart, h.clear, same_all h.quiet quiet, top,
    thread, (others'.same lib (lock.same first) (same (.tail _ (.head _)) two)
      (fun x hit => third x (part x hit)) ((third.read (by region)).trans free)
        fun r mem => ?_).renew (cs := cs) far fun r mem => ?_⟩
  · rcases BestStore.mem_renew.mp mem with mem | mem
    · exact (new r mem).trace fun o one => h.fresh o (BestStore.coins_sub one)
    · exact (h.fresh r (BestStore.others_sub mem)).last (others.held r mem)
  · exact bytes r ((BestStore.mem_renew.mp mem).resolve_left fun mem => nomatch mem)
  · exact (new r mem).off now.first fun o one => h.index.off o (BestStore.coins_sub one)

end BtcLean.Impl.ISA.RV64.Chain
