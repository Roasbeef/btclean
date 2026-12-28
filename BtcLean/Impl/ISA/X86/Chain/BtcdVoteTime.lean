import BtcLean.Impl.ISA.RV64.Chain.BtcdVoteTime
import BtcLean.Impl.ISA.X86.Chain.BtcdPastMedian
import BtcLean.Impl.ISA.X86.Chain.BtcdTime
import BtcLean.Impl.ISA.X86.Chain.Go.TimerAt

/-!
  # The start of a vote in btcd on x86-64

  A soft fork starts at a time. btcd compares it with the median time of the block behind
  which the vote would start.

  Checked claims:
  * `leads_starterStarted`: the answer is true exactly if the median time has reached the
    start.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView epoch hashKey)
open BtcLean.Impl.ISA.RV64.Chain
  (VoteSite free_same medianTimePast_lt time_ne_zero stamp_toInt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h : BlockHeader} {T : Hash256 → List BlockHeader} {b i : Word} {f : List (BitVec 8) → Word}
  {n : Nat} {t : Option Nat} {g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- `HasStarted` compares the median time behind the header at RBX with the start. -/
theorem leads_starterStarted (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G.base S V T b i f n) (timer : TimerAt G S (r 0) b t)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (i + 40#64, 4)] []
      (G.deep + 128 + 80 + 256 + 200 + 88) (14 * G.fee + 176))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (free : readLE m (i + 40#64) 4 = 0#64) (head : HeaderAt G S (r 3) h)
    (known : T h.prevBlockHash ≠ []) (low : (T h.prevBlockHash).length + 1 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64StarterStartedBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64StarterStartedBase, r, g, m, fs⟩
        [(r 4 + 8#64, 16), (i + 40#64, 4)] (14 * G.fee + 176) fun q heap =>
          (q 0).setWidth 8 =
            (if ∀ s ∈ t, s ≤ medianTimePast (h :: T h.prevBlockHash) then 1#8 else 0#8) ∧
          q 3 = 0#64 ∧ readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨votes, header, index, work, time⟩ := code
  have lock := site.lock
  obtain ⟨shown, own, table, clock, nanos, seconds, small⟩ := timer
  have shown₁ : Shown (reads G.p) 8 (0xb0b860#64, 32) := libs.votes.clock.shown
  have own₁ : Within S.I (0xb0b860#64, 32) := libs.votes.clock.constant.own
  have method : readLE S.start 0xb0b878#64 8 = 0x7bf6a0#64 :=
    libs.votes.clock.constant.read 24 8 0x7bf6a0 (by decide)
  replace table : readLE S.start (r 0) 8 = 0xb0b860#64 := table
  xgo_start 80
  xgo_run
  cases t with
  | none =>
    rw [Option.elim_none, ite_eq_left rfl]
    xgo_run
    xgo_return
    exact ⟨(ite_eq_left (by simp)).symm, trivial, free_same free (by region)⟩
  | some s =>
  have limit := small s rfl
  have below := medianTimePast_lt (h := h) (T h.prevBlockHash)
  rw [Option.elim_some, ite_eq_right (time_ne_zero limit)]
  simp only [Option.elim_some] at seconds
  xgo_run
  have site' := clock ▸ site
  xgo_call leads_pastMedian (h := h) libs with q₁ heap ⟨at0, at3, at1, at7, unlocked⟩
  case call.code => constructor <;> assumption
  replace unlocked := free_same (m' := heap) unlocked (by region)
  xgo_run
  xgo_call leads_timeAfter time with q₂ heap after
  replace unlocked := free_same (m' := heap) unlocked (by region)
  rw [stamp_toInt limit, stamp_toInt (by omega)] at after
  by_cases later : s < medianTimePast (h :: T h.prevBlockHash)
  · rw [ite_eq_left (by omega)] at after
    xgo_run
    rw [after, ite_eq_right (by decide)]
    xgo_run
    xgo_return
    exact ⟨(ite_eq_left (by simpa using later.le)).symm, trivial, unlocked⟩
  · rw [ite_eq_right (by omega)] at after
    xgo_run
    rw [after, ite_eq_left rfl]
    xgo_run
    xgo_call leads_timeEqual time with q₃ heap equal
    replace unlocked := free_same (m' := heap) unlocked (by region)
    xgo_run
    xgo_return
    have reached : BitVec.ofNat 64 (medianTimePast (h :: T h.prevBlockHash) + epoch) =
        BitVec.ofNat 64 (s + epoch) ↔ s ≤ medianTimePast (h :: T h.prevBlockHash) := by
      refine ⟨fun eq => ?_, fun le => by
        rw [show medianTimePast (h :: T h.prevBlockHash) = s by omega]⟩
      have := congrArg BitVec.toInt eq
      rw [stamp_toInt limit, stamp_toInt (by omega)] at this
      omega
    refine ⟨?_, trivial, unlocked⟩
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    rw [equal]
    exact if_congr reached rfl rfl

end BtcLean.Impl.ISA.X86.Chain
