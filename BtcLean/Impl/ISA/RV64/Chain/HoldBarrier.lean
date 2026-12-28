import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # Write barriers in a reorganization

  A store of a pointer has two paths. One of them notes the pointers in the buffer of the
  write barrier. They meet again behind the store.

  Checked claims:
  * `HoldRun.barrier`: a call of the write barrier returns free places of its buffer.
  * `HoldRun.meet`: the rest of a run after two paths.
  * `HoldRun.scratched` and `HoldRun.spared`: a store to a place of the buffer keeps the run.
  * `HoldRun.met` and `HoldRun.met_scratch`: the ends of the two paths.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t pc at_ : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q r : Nat → Word} {m m' start : Memory}
  {post : State → Prop} {rest : (Nat → Word) → Prop} {spot : Word × Nat}

/-- The state where the paths meet. The memory `start` is that of the branch. -/
def HoldMeet (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (start : Memory) (at_ : Word)
    (rest : (Nat → Word) → Prop) (x : State) : Prop :=
  x.pc = at_ ∧ rest x.regs ∧ HoldRun G V C S H f n s t l W c depth e x.regs x.mem ∧
    Spares f [] start x.mem

/-- The two sides of a branch meet at the address `at_`. -/
theorem HoldRun.meet (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (stores : Changes f m m') (top : r 2 = q 2)
    (thread : r 27 = q 27) (path : HoldRun G V C S H f n s t l W c depth e r m' →
      Leads G.p G.lib ⟨pc, r, m'⟩ (HoldMeet G V C S H f n s t l W c depth e m' at_ rest))
    (next : ∀ q heap, rest q → HoldRun G V C S H f n s t l W c depth e q heap →
      Spares f [] m' heap → Frozen G.p m' heap → Leads G.p G.lib ⟨at_, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  refine ((path (run.scratch lib coins stores top thread)).frozen G.keep).bind fun x both => ?_
  obtain ⟨⟨at_, keep, run, spares⟩, frozen⟩ := both
  obtain ⟨_, q, heap⟩ := x
  subst at_
  exact next q heap keep run spares frozen

/-- The side that has reached this address without a store. -/
theorem HoldRun.met (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (top : r 2 = q 2) (thread : r 27 = q 27) (keep : rest r)
    (here : pc = at_) :
    Leads G.p G.lib ⟨pc, r, m⟩ (HoldMeet G V C S H f n s t l W c depth e m at_ rest) :=
  .done ⟨here, keep, run.scratch lib coins (fun _ _ => rfl) top thread, fun _ _ _ _ _ => rfl⟩

/-- A range that nobody relies on meets none of the ranges of the function. -/
theorem HoldRun.aside (run : HoldRun G V C S H f n s t l W c depth e q m)
    (free : Scratch G m spot) : Away spot (holdRanges H.i H.v f) := fun r mem =>
  run.now.scratch_away free r (List.mem_append_left _ mem)

/-- A store to a range that nobody relies on keeps the run. -/
theorem HoldRun.scratched (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (free : Scratch G m spot)
    (stores : Changes [spot] m m') : HoldRun G V C S H f n s t l W c depth e q m' := by
  have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
  have after := (run.now.scratch free).stores (stores.mono fun _ mem => by
    rw [List.mem_singleton.mp mem]; exact List.mem_cons_self)
  have far {y : Word} (safe : G.heap.Safe H.sp m y) : m' y = m y :=
    stores y (outside_iff.mpr fun v one other => by
      obtain rfl := List.mem_singleton.mp one
      exact (free y other).2.2 safe.live)
  have held {r : Word × Nat} (one : Held G H.sp m r) : Same r m m' := fun y hit =>
    far (one y hit)
  have mine {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) : Same r m m' :=
    held (run.now.held r mem)
  have two := mine (List.mem_append_left _ (.tail _ (.head _)))
  have three := mine (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have bytes : ∀ r ∈ s.ranges, Same r m m' := fun r mem => held (run.pool.held r mem)
  refine ⟨run.toHoldState.next lib (after.less (fun r mem =>
    ⟨r, .tail _ mem, .refl⟩) self self le_rfl le_rfl)
    { run.pool with held := fun r mem y hit => ?_ } run.apart run.clear
    (fun r mem => mine (List.mem_append_right _ mem)) bytes
    (run.index.lock.same (mine (List.mem_append_left _ (.head _)))) two
    (fun x hit => three x (part x hit)) ((three.read (by region)).trans run.index.free)
    run.top run.thread, coins.same run.coins fun r mem => bytes r (BestStore.coins_sub mem)⟩
  have safe := run.pool.held r mem y hit
  refine ⟨?_, safe.user, safe.high⟩
  rw [live_same (S := S) (w := [spot]) (fun v one z hit => ?_) stores]
  · exact safe.live
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨(free z hit).1, (free z hit).2.1, fun input => (free z hit).2.2
      (run.now.world.live z input)⟩

/-- A store to a range that nobody relies on keeps the ranges of the function. -/
theorem HoldRun.spared (run : HoldRun G V C S H f n s t l W c depth e q m)
    (free : Scratch G m spot) (stores : Changes [spot] m m') : Spares f [] m m' :=
  fun r mem y hit _ => stores y (outside_iff.mpr fun v one other => by
    obtain rfl := List.mem_singleton.mp one
    exact (free y other).2.2
      (run.now.held r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) y hit).live)

/-- The side that has written to a range that nobody relies on. -/
theorem HoldRun.met_scratch (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (spares : Spares f [] start m)
    (free : Scratch G m spot) (stores : Changes [spot] m m') (top : r 2 = q 2)
    (thread : r 27 = q 27) (keep : rest r) (here : pc = at_) :
    Leads G.p G.lib ⟨pc, r, m'⟩ (HoldMeet G V C S H f n s t l W c depth e start at_ rest) := by
  have after := run.scratched lib coins free stores
  refine .done ⟨here, keep, ⟨⟨after.now, after.pool, after.fresh, after.site, after.off,
    after.apart, after.clear, after.quiet, top.trans after.top, thread.trans after.thread,
    after.index⟩, after.coins⟩, fun r mem y hit off =>
    (run.spared free stores r mem y hit off).trans (spares r mem y hit off)⟩

/-- A call of the write barrier returns free places of its buffer. -/
theorem HoldRun.barrier (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (entry : Barrier G pc k) (args : Covered [(H.sp + 8#64, 8)] f)
    (top : r 2 = q 2) (thread : r 27 = q 27) (deep : G.deep + 512 ≤ depth)
    (link : (r 1).toNat % 2 = 0)
    (next : ∀ q' heap, Keeps barrierKeeps q' r →
      Owned G.p.readable G.p.writable 8 (q' 24, k) → Scratch G heap (q' 24, k) →
      HoldRun G V C S H f n s t l W c depth e q' heap → Spares f [] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨r 1, q', heap⟩ post) : Leads G.p G.lib ⟨pc, r, m⟩ post := by
  have run := run.scratch lib coins (fun _ _ => rfl) top thread
  have none {v : List (Word × Nat)} : Covered [] v := fun _ mem => nomatch mem
  have ready : Ready G S r m [] [] G.deep 0 := run.start (rs := []) (qs := []) (ks := []) link args
    none none (fun _ mem => nomatch mem) (by omega) (Nat.zero_le _) trivial
  refine leads_keep run.now run.pool (entry S r m ready) .refl run.top run.thread none none
    (fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩) (Nat.zero_le _)
    fun q' heap top thread _ now _ spares ⟨pool, bytes, keeps, own, spot⟩ frozen => ?_
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) : Same r m heap :=
    fun x hit => spares r mem x hit (outside_iff.mpr fun _ mem => nomatch mem)
  have two := same (List.mem_append_left _ (.tail _ (.head _)))
  have three := same (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  exact next q' heap keeps own spot ⟨run.toHoldState.next lib now pool run.apart run.clear
    (fun r mem => same (List.mem_append_right _ mem)) bytes
    (run.index.lock.same (same (List.mem_append_left _ (.head _)))) two
    (fun x hit => three x (part x hit)) ((three.read (by region)).trans run.index.free) top thread,
      coins.same run.coins fun r mem => bytes r (BestStore.coins_sub mem)⟩
    (fun r mem x hit _ => same (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) x hit)
    frozen

end BtcLean.Impl.ISA.RV64.Chain
