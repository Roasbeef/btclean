import BtcLean.Impl.ISA.RV64.Chain.Go.CheckerAt
import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.X86.Chain.BtcdNodeHeader
import BtcLean.Impl.ISA.X86.Chain.BtcdVoteTime
import BtcLean.Impl.ISA.X86.Chain.Go.ForkAt
import BtcLean.Impl.ISA.X86.Chain.Go.Freeze
import BtcLean.Impl.ISA.X86.Chain.VoteSite

/-!
  # Whether a soft fork has started, in btcd on x86-64

  btcd asks the soft fork whether its vote has started behind a block. The checker builds
  the header of the block and hands it to the start of the vote.

  Checked claims:
  * `leads_starterKept`: the start of the vote can read a header that the run has just
    built.
  * `leads_checkerStarted`: the answer is true exactly if the median time behind the block
    has reached the start.
  * `leads_pointerStarted`: the method behind a pointer gives the same answer.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (ChainAt CheckerAt Given IndexView Lasting extends_keep copy_words live_same)
open BtcLean.Impl.ISA.RV64.Chain (VoteSite free_same)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h y : BlockHeader} {l : List BlockHeader} {T : Hash256 → List BlockHeader} {d b i : Word}
  {f : List (BitVec 8) → Word} {n : Nat} {t : Option Nat} {F : SoftFork} {g : Flags} {fs : Word}

/-- The median time does not depend on the hash of the previous block. -/
private theorem medianTimePast_parent (H : Hash256) :
    medianTimePast ({ h with prevBlockHash := H } :: l) = medianTimePast (h :: l) := rfl

set_option maxRecDepth 65536 in
/-- `HasStarted` of the start of a vote, with a header that lies in memory of the run. -/
theorem leads_starterKept (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G.base S V T b i f n) (timer : TimerAt G S (r 0) b t)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (i + 40#64, 4)] []
      (G.deep + 128 + 80 + 256 + 200 + 88) (14 * G.fee + 176))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (free : readLE m (i + 40#64) 4 = 0#64) (made : HeaderWords m (r 3) h)
    (shown : Shown (reads G.p) 8 (r 3, 104)) (last : Lasting G.base m (r 3, 104))
    (away : Away (r 4 + 8#64, 16) [(r 3, 104)]) (apart : Away (i + 40#64, 4) [(r 3, 104)])
    (known : T h.prevBlockHash ≠ []) (low : (T h.prevBlockHash).length + 1 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64StarterStartedBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64StarterStartedBase, r, g, m, fs⟩
        [(r 4 + 8#64, 16), (i + 40#64, 4)] (14 * G.fee + 176) fun q heap =>
          (q 0).setWidth 8 =
            (if ∀ s ∈ t, s ≤ medianTimePast (h :: T h.prevBlockHash) then 1#8 else 0#8) ∧
          q 3 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64) := by
  have more := extends_keep (rs := [(r 3, 104)]) ready.world.still
  refine leads_starterStarted (libs.more more) code (voteSite_more libs.lib site more)
    (timer.more more) (ready.keep (K := [(r 3, 104)]) (List.forall_mem_singleton.mpr last) ?_)
    spill free (made.header shown) known low
  simp only [List.forall_mem_cons]
  exact ⟨away, apart, List.forall_mem_nil _⟩

set_option maxRecDepth 65536 in
/-- `HasStarted` compares the median time behind the node at RCX with the start. -/
theorem leads_checkerStarted (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G.base S V T (r 3) i f n) (fork : ForkAt G S (r 0) (r 3) F)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (i + 40#64, 4)] []
      (G.deep + 128 + 80 + 256 + 200 + 88 + 144) (15 * G.fee + 176))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (free : readLE m (i + 40#64) 4 = 0#64) (chain : ChainAt G.base S (r 1) (h :: y :: l))
    (known : T y.hash = y :: l) (low : l.length + 2 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64CheckerStartedBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CheckerStartedBase, r, g, m, fs⟩
        [(r 4 + 8#64, 24), (i + 40#64, 4)] (15 * G.fee + 176) fun q heap =>
          (q 0).setWidth 8 =
            (if ∀ s ∈ F.start, s ≤ medianTimePast (h :: y :: l) then 1#8 else 0#8) ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  have code' := code
  have unread := free
  obtain ⟨votes, header, index, work, time⟩ := code'
  have lock := site.lock
  have flag := libs.rt.flag
  have shown := fork.shown
  have own := fork.own
  have table : readLE S.start (r 0 + 16#64) 8 = 0xafc3e0#64 := fork.starter
  have shown₁ : Shown (reads G.p) 8 (0xafc3e0#64, 32) := libs.votes.starter.shown
  have own₁ : Within S.I (0xafc3e0#64, 32) := libs.votes.starter.constant.own
  have method : readLE S.start 0xafc3f8#64 8 = 0x773840#64 :=
    libs.votes.starter.constant.read 24 8 0x773840 (by decide)
  have type : Within S.I (0xa6e800#64, 48) := libs.votes.header.constant.own
  have size : readLE S.start 0xa6e800#64 8 = 104#64 :=
    libs.votes.header.constant.read 0 8 104 (by decide)
  have shown₂ : Shown (reads G.p) 8 (0xa6e800#64, 48) := libs.votes.header.shown
  xgo_start 136
  xgo_run
  xgo_call libs.rt.newObject _ _ _ _ _ 104 8 with q₁ heap ⟨fresh, obj, zeros⟩
  clear zeros
  replace free := free_same (m' := heap) free (by region)
  xgo_run
  xgo_call leads_nodeHeader (h := h) (y := y) (l := l) votes libs.globals with q₂ heap made
  replace free := free_same (m' := heap) free (by region)
  xgo_run
  refine leads_meet now (at_ := 0x7c6216#64)
    (rest := fun q => Forward q ∧ q 4 = r 4 + 18446744073709551480#64 ∧ q 5 = r 4 - 8#64 ∧
      q 14 = G.thread ∧ q 46 = 0#64 ∧ q 47 = 0#64) ?_ ?_
  · refine leads_branch (fun off => ?_) fun on => ?_
    · refine .done ⟨rfl, rfl, ?_, now, fun _ _ _ _ _ => rfl⟩
      xgo_values
    · xgo_run
      xgo_call libs.quiet.move _ _ _ _ _ 104 with u heap' ⟨⟩
      have push : Changes [(r 4 + 18446744073709551472#64, 8)] heap
          (Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551472#64) 8151574#64) := by region
      refine .done ⟨rfl, rfl, ?_, now, fun s mem x hit off =>
        (spares s (by simp_all) x hit (outside_iff.mpr fun _ no => by cases no)).trans
          (push x off)⟩
      xgo_values
  · intro q flags heap' keep now still spares frozen
    obtain ⟨forward', top, frame', thread', low', high'⟩ := keep
    x_transport frozen
    replace free := free_same (m' := heap') free (by region)
    xgo_run 211
    refine leads_have (fun heap => HeaderWords heap (q₁ 0) { h with prevBlockHash := y.hash })
      (made.copy (copy_words (n := 13) fun k lt => ?_)) fun done => ?_
    · interval_cases k
      all_goals simp only [readMemory, Nat.reduceMul, BitVec.add_assoc, addLiterals,
        BitVec.add_zero]
    xgo_run
    xgo_call leads_starterKept (h := { h with prevBlockHash := y.hash }) (t := F.start) libs
      ⟨votes, header, index, work, time⟩ site with q₃ heap ⟨answer, _, unlocked⟩
    case call.timer => exact fork.start
    case call.made => exact done.same (by region)
    case call.last =>
      have last := (now.made (q₁ 0, 104) (by simp)).lasting now.first (List.forall_mem_nil _)
      exact last.grown fun x live => by
        rw [live_same (m := heap') now.able (by region)]
        exact live
    case call.known =>
      rw [known]
      exact List.cons_ne_nil _ _
    case call.low =>
      rw [known]
      exact low
    rw [known, medianTimePast_parent] at answer
    xgo_run
    xgo_return
    exact ⟨answer, unlocked⟩

set_option maxRecDepth 65536 in
/-- `HasStarted` through a pointer compares the median time behind the node at RBX with the
start. -/
theorem leads_pointerStarted (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G.base S V T b i f n) (ask : CheckerAt G.base m (r 0) d b)
    (fork : ForkAt G S d b F)
    (ready : Ready G S r m [(i + 40#64, 4)] [(r 0, 16)]
      (G.deep + 128 + 80 + 256 + 200 + 88 + 184) (15 * G.fee + 176))
    (free : readLE m (i + 40#64) 4 = 0#64) (chain : ChainAt G.base S (r 3) (h :: y :: l))
    (known : T y.hash = y :: l) (low : l.length + 2 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64PointerStartedBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64PointerStartedBase, r, g, m, fs⟩ [(i + 40#64, 4)]
        (15 * G.fee + 176) fun q heap =>
          (q 0).setWidth 8 =
            (if ∀ s ∈ F.start, s ≤ medianTimePast (h :: y :: l) then 1#8 else 0#8) ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨votes, header, index, work, time⟩ := code
  obtain ⟨some, shown, parameters, chained⟩ := ask
  replace shown : Shown (reads G.p) 8 (r 0, 16) := shown
  have lock := site.lock
  have unread := free
  xgo_start 32
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  xgo_call leads_checkerStarted (h := h) libs ⟨votes, header, index, work, time⟩ site
    with q heap ⟨answer, unlocked⟩
  xgo_run
  xgo_return
  exact ⟨answer, unlocked⟩

end BtcLean.Impl.ISA.X86.Chain
