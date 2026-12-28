import BtcLean.Impl.ISA.RV64.Chain.BtcdPastMedian
import BtcLean.Impl.ISA.RV64.Chain.BtcdTime
import BtcLean.Impl.ISA.RV64.Chain.Go.TimerAt

/-!
  # The start and the end of a vote in btcd on RV64

  The methods `HasStarted` and `HasEnded` compare the median time behind a header with
  the time of the vote. A missing start means that the vote has started, and a missing
  end that it has not ended.

  Checked claims:
  * `leads_starterStarted`: the vote has started if the median time is not below the start.
  * `leads_enderEnded`: the vote is over if the median time is not below the end.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BtcLean.Consensus

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {h : BlockHeader} {T : Hash256 → List BlockHeader} {b i : Word} {f : List (BitVec 8) → Word}
  {n : Nat} {t : Option Nat}

/-- A median time is the time of a header. -/
theorem medianTimePast_lt (l : List BlockHeader) : medianTimePast (h :: l) < 2 ^ 32 := by
  obtain ⟨x, -, eq⟩ := medianTimePast_mem (List.cons_ne_nil h l)
  rw [eq]
  exact x.time.toNat_lt

/-- A time after 1970 is not the zero time. -/
theorem time_ne_zero {k : Nat} (small : k < 2 ^ 61) : BitVec.ofNat 64 (k + epoch) ≠ 0#64 := by
  intro eq
  have := congrArg BitVec.toNat eq
  have : epoch < 2 ^ 61 := by decide
  have : 0 < epoch := by decide
  simp only [BitVec.toNat_ofNat] at *
  omega

/-- If the time `j` is not behind the time `k`, then it has reached `k` only if both are
equal. -/
theorem time_reached {k j : Nat} (small : k < 2 ^ 61) (small' : j < 2 ^ 61) (early : ¬k < j) :
    (if BitVec.ofNat 64 (j + epoch) = BitVec.ofNat 64 (k + epoch) then 1#64 else 0#64) =
      if k ≤ j then 1#64 else 0#64 := by
  refine if_congr ⟨fun eq => ?_, fun le => by rw [show j = k by omega]⟩ rfl rfl
  have := congrArg BitVec.toInt eq
  rw [stamp_toInt small, stamp_toInt small'] at this
  omega

set_option maxRecDepth 65536 in
/-- `HasStarted` compares the median time behind the header at X11 with the start. -/
theorem leads_starterStarted (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G S V T b i f n) (timer : TimerAt G S (r 10) b t)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (i + 40#64, 4)] []
      (G.deep + 128 + 72 + 256 + 192 + 80) (14 * G.fee + 176))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (free : readLE m (i + 40#64) 4 = 0#64) (head : HeaderAt G S (r 11) h)
    (known : T h.prevBlockHash ≠ []) (low : (T h.prevBlockHash).length + 1 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64StarterStartedBase, r, m⟩
      (Returned G ⟨btcdRV64StarterStartedBase, r, m⟩ [(r 2 + 8#64, 16), (i + 40#64, 4)]
        (14 * G.fee + 176) fun q heap =>
          q 10 = (if ∀ s ∈ t, s ≤ medianTimePast (h :: T h.prevBlockHash) then 1#64 else 0#64) ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  have lock := site.lock
  obtain ⟨shown, own, table, clock, nanos, seconds, small⟩ := timer
  have shown₁ : Shown G.p.readable 8 (0x5e85c0#64, 32) := libs.votes.clock.shown
  have own₁ : Within S.I (0x5e85c0#64, 32) := libs.votes.clock.constant.own
  have method : readLE S.start 0x5e85d8#64 8 = 0x2f1378#64 :=
    libs.votes.clock.constant.read 24 8 0x2f1378 (by decide)
  replace table : readLE S.start (r 10) 8 = 0x5e85c0#64 := table
  go_start 80
  go_run
  cases t with
  | none =>
    rw [Option.elim_none, ite_eq_left rfl]
    go_run
    go_return
    exact ⟨(ite_eq_left (by simp)).symm, free_same free (by region)⟩
  | some s =>
  have limit := small s rfl
  have below := medianTimePast_lt (h := h) (T h.prevBlockHash)
  rw [Option.elim_some, ite_eq_right (time_ne_zero limit)]
  simp only [Option.elim_some] at seconds
  go_run
  have site' := clock ▸ site
  go_call leads_pastMedian (h := h) libs with q₁ heap ⟨at10, at11, at12, at13, unlocked⟩
  · constructor <;> assumption
  · exact free_same free (by region)
  go_run
  go_call leads_timeAfter time with q₂ heap after
  replace unlocked := free_same (m' := heap) unlocked (by region)
  rw [stamp_toInt limit, stamp_toInt (by omega)] at after
  by_cases later : s < medianTimePast (h :: T h.prevBlockHash)
  · rw [ite_eq_left (by omega)] at after
    go_run
    go_return
    exact ⟨(ite_eq_left (by simpa using later.le)).symm, unlocked⟩
  · rw [ite_eq_right (by omega)] at after
    go_run
    go_call leads_timeEqual time with q₃ heap equal
    replace unlocked := free_same (m' := heap) unlocked (by region)
    go_run
    go_return
    refine ⟨?_, unlocked⟩
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    exact time_reached limit (by omega) later

set_option maxRecDepth 65536 in
/-- `HasEnded` compares the median time behind the header at X11 with the end. -/
theorem leads_enderEnded (libs : VoteLibs G S V) (code : VoteCode G m)
    (site : VoteSite G S V T b i f n) (timer : TimerAt G S (r 10) b t)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (i + 40#64, 4)] []
      (G.deep + 128 + 72 + 256 + 192 + 80) (14 * G.fee + 176))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (free : readLE m (i + 40#64) 4 = 0#64) (head : HeaderAt G S (r 11) h)
    (known : T h.prevBlockHash ≠ []) (low : (T h.prevBlockHash).length + 1 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64EnderEndedBase, r, m⟩
      (Returned G ⟨btcdRV64EnderEndedBase, r, m⟩ [(r 2 + 8#64, 16), (i + 40#64, 4)]
        (14 * G.fee + 176) fun q heap =>
          q 10 = (if ∃ s ∈ t, s ≤ medianTimePast (h :: T h.prevBlockHash) then 1#64 else 0#64) ∧
          readLE heap (i + 40#64) 4 = 0#64) := by
  obtain ⟨jumps, votes, header, index, work, time⟩ := code
  have lock := site.lock
  obtain ⟨shown, own, table, clock, nanos, seconds, small⟩ := timer
  have shown₁ : Shown G.p.readable 8 (0x5e85c0#64, 32) := libs.votes.clock.shown
  have own₁ : Within S.I (0x5e85c0#64, 32) := libs.votes.clock.constant.own
  have method : readLE S.start 0x5e85d8#64 8 = 0x2f1378#64 :=
    libs.votes.clock.constant.read 24 8 0x2f1378 (by decide)
  replace table : readLE S.start (r 10) 8 = 0x5e85c0#64 := table
  go_start 80
  go_run
  cases t with
  | none =>
    rw [Option.elim_none, ite_eq_left rfl]
    go_run
    go_return
    exact ⟨(ite_eq_right (by simp)).symm, free_same free (by region)⟩
  | some s =>
  have limit := small s rfl
  have below := medianTimePast_lt (h := h) (T h.prevBlockHash)
  rw [Option.elim_some, ite_eq_right (time_ne_zero limit)]
  simp only [Option.elim_some] at seconds
  go_run
  have site' := clock ▸ site
  go_call leads_pastMedian (h := h) libs with q₁ heap ⟨at10, at11, at12, at13, unlocked⟩
  · constructor <;> assumption
  · exact free_same free (by region)
  go_run
  go_call leads_timeAfter time with q₂ heap after
  replace unlocked := free_same (m' := heap) unlocked (by region)
  rw [stamp_toInt limit, stamp_toInt (by omega)] at after
  by_cases later : s < medianTimePast (h :: T h.prevBlockHash)
  · rw [ite_eq_left (by omega)] at after
    go_run
    go_return
    exact ⟨(ite_eq_left (by simpa using later.le)).symm, unlocked⟩
  · rw [ite_eq_right (by omega)] at after
    go_run
    go_call leads_timeEqual time with q₃ heap equal
    replace unlocked := free_same (m' := heap) unlocked (by region)
    go_run
    go_return
    refine ⟨?_, unlocked⟩
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    exact time_reached limit (by omega) later

end BtcLean.Impl.ISA.RV64.Chain
