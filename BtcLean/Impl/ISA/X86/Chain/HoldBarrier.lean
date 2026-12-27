import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.HoldCall

/-!
  # Write barriers in the functions of a reorganization on x86-64

  Compiled Go code asks the garbage collector before it stores a pointer. If the collector is
  marking, then the code calls a function of the runtime. The two paths meet behind the call.

  Checked claims:
  * `HoldRun.meet`: both paths of a write barrier meet at one address.
  * `HoldRun.met`, `HoldRun.met_scratch`: a path has reached this address.
  * `HoldCall.barrier`: the call of the runtime returns free places of its buffer.
  * `HoldCore.aside`: such a place meets none of the ranges of the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given Held IndexView Scratch live_same)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t pc at_ fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q r : Nat → Word} {g : Flags}
  {m m' start pushed : Memory} {post : State → Prop} {rest : (Nat → Word) → Prop}
  {spot : Word × Nat}

/-- The state where the paths meet. The memory `start` is that of the branch. -/
def HoldMeet (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (start : Memory) (at_ fs : Word)
    (rest : (Nat → Word) → Prop) (x : State) : Prop :=
  x.pc = at_ ∧ x.fsBase = fs ∧ rest x.regs ∧ HoldRun G V C S H f n s t l W c depth e x.regs x.mem ∧
    Spares f [(H.sp, 8)] start x.mem

/-- The two sides of a branch meet at the address `at_`. -/
theorem HoldRun.meet (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (stores : Changes f m m') (regs : HoldRegs G (H.sp + 8#64) r)
    (path : HoldRun G V C S H f n s t l W c depth e r m' →
      Leads G.p G.lib ⟨pc, r, g, m', fs⟩ (HoldMeet G V C S H f n s t l W c depth e m' at_ fs rest))
    (next : ∀ q g heap, rest q → HoldRun G V C S H f n s t l W c depth e q heap →
      Spares f [(H.sp, 8)] m' heap → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨at_, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, g, m', fs⟩ post := by
  refine ((path (run.stores lib coins stores regs)).frozen G.keep).bind fun x both => ?_
  obtain ⟨⟨at_, tls, keep, run, spares⟩, frozen⟩ := both
  obtain ⟨_, q, g, heap, seg⟩ := x
  change seg = fs at tls
  subst at_ tls
  exact next q g heap keep run spares frozen

/-- The side that has reached this address without a store. -/
theorem HoldRun.met (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (regs : HoldRegs G (H.sp + 8#64) r) (keep : rest r)
    (here : pc = at_) :
    Leads G.p G.lib ⟨pc, r, g, m, fs⟩ (HoldMeet G V C S H f n s t l W c depth e m at_ fs rest) :=
  .done ⟨here, rfl, keep, run.stores lib coins (fun _ _ => rfl) regs, fun _ _ _ _ _ => rfl⟩

/-- A range that nobody relies on meets none of the ranges of the function. -/
theorem HoldCore.aside (run : HoldCore G V C S H f n s t l W c depth e m)
    (free : Scratch G.base m spot) : Away spot (holdRanges H.i H.v f) := fun r mem =>
  run.now.scratch_away free r (List.mem_append_left _ mem)

/-- The side that has written to a range that nobody relies on. It has made a call before. -/
theorem HoldRun.met_scratch (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (spares : Spares f [] pushed m)
    (push : Changes [(H.sp, 8)] start pushed) (free : Scratch G.base m spot)
    (stores : Changes [spot] m m') (regs : HoldRegs G (H.sp + 8#64) r) (keep : rest r)
    (here : pc = at_) : Leads G.p G.lib ⟨pc, r, g, m', fs⟩
      (HoldMeet G V C S H f n s t l W c depth e start at_ fs rest) := by
  have self {v : List (Word × Nat)} : Covered v v := fun r mem => ⟨r, mem, .refl⟩
  have after := (run.now.scratch free).stores (stores.mono fun _ mem => by
    rw [List.mem_singleton.mp mem]; exact List.mem_cons_self)
  have far {y : Word} (safe : G.heap.Safe H.sp m y) : m' y = m y :=
    stores y (outside_iff.mpr fun v one other => by
      obtain rfl := List.mem_singleton.mp one
      exact (free y other).2.2 safe.live)
  have held {r : Word × Nat} (one : Held G.base H.sp m r) : Same r m m' := fun y hit =>
    far (one y hit)
  have mine {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) : Same r m m' :=
    held (run.now.held r mem)
  have two := mine (List.mem_append_left _ (.tail _ (.head _)))
  have three := mine (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have bytes : ∀ r ∈ s.ranges, Same r m m' := fun r mem => held (run.pool.held r mem)
  refine .done ⟨here, rfl, keep, ⟨HoldCore.next run.toHoldRun lib coins (after.less
    (fun r mem => ⟨r, .tail _ mem, .refl⟩) self self le_rfl le_rfl)
    { run.pool with held := fun r mem y hit => ?_ } run.apart run.clear
    (fun r mem => mine (List.mem_append_right _ mem)) bytes
    (run.index.lock.same (mine (List.mem_append_left _ (.head _)))) two
    (fun x hit => three x (part x hit)) ((three.read (by region)).trans run.index.free),
      run.high, regs⟩,
    fun r mem y hit off => (mine (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) y
      hit).trans ((spares r mem y hit (outside_iff.mpr fun _ no => nomatch no)).trans
        (push y off))⟩
  have safe := run.pool.held r mem y hit
  refine ⟨?_, safe.user, safe.high⟩
  rw [live_same (S := S) (w := [spot]) (fun v one z hit => ?_) stores]
  · exact safe.live
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨(free z hit).1, (free z hit).2.1, fun input => (free z hit).2.2
      (run.now.world.live z input)⟩

/-- A call of the write barrier returns free places of its buffer. -/
theorem HoldCall.barrier (run : HoldCall G V C S H f n s t l W c depth e r m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (entry : Barrier G pc k)
    (args : Covered [holdArgs H.sp] f) (deep : G.deep + 512 ≤ depth)
    (next : ∀ q g heap, Keeps barrierKeeps q r →
      Owned (reads G.p) (writes G.p) 8 (q 11, k) → Scratch G.base heap (q 11, k) →
      HoldRun G V C S H f n s t l W c depth e q heap → Spares f [] m heap →
      Frozen (user G.p) m heap → Leads G.p G.lib ⟨readLE m H.sp 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, g, m, fs⟩ post := by
  have none {v : List (Word × Nat)} : Covered [] v := fun _ mem => nomatch mem
  have ready : Ready G S r m [] [] G.deep 0 := run.start (rs := []) (qs := []) (ks := []) args
    none none (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) (by omega) (Nat.zero_le _)
    trivial
  refine leads_keep run.now run.pool (entry S r g m fs ready) .refl run.regs.top none none
    (fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩) (Nat.zero_le _)
    fun q' g' heap top same' forward _ now _ spares ⟨pool, bytes, keeps, own, spot⟩ frozen => ?_
  rw [run.regs.top]
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) : Same r m heap :=
    fun x hit => spares r mem x hit (outside_iff.mpr fun _ mem => nomatch mem)
  have two := same (List.mem_append_left _ (.tail _ (.head _)))
  have three := same (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  exact next q' g' heap keeps own spot (run.back (HoldCore.next run.toHoldRun lib coins now pool
    run.apart run.clear (fun r mem => same (List.mem_append_right _ mem)) bytes
    (run.index.lock.same (same (List.mem_append_left _ (.head _)))) two
    (fun x hit => three x (part x hit)) ((three.read (by region)).trans run.index.free)) top same'
      forward)
    (fun r mem x hit _ => same (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) x hit)
    frozen

end BtcLean.Impl.ISA.X86.Chain
