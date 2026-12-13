import BtcLean.Impl.ISA.RV64.EvalOverCount
import BtcLean.Impl.ISA.RV64.VerifyLocking

/-!
  # The verifier frame across a locking interpreter failure

  A failing EvalScript call writes the same execution data as a
  successful call and reports a different four-byte status. Both
  stores miss the caller's headers and save area.

  Checked claims:
  * The reader frame lies below the verifier frame.
  * A count or read failure preserves the verifier's unallocated stacks
    and saved registers, including the saved guard.
  * Reads outside the three frames and status slot are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m out heap : Memory}
  {base eval sp guard canary err : Word} {s t : State}

/-- The reader's 112-byte frame is disjoint from the outer verifier. -/
theorem readerApart (sp : Word) : DisjointRead (child sp + -112) 112 sp 720 := by
  intro i hi
  rw [child, BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm sp,
    BitVec.add_sub_cancel, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change 112 ≤ (2 ^ 64 - (2 ^ 64 - 1856) + i % 2 ^ 64) % 2 ^ 64
  omega

private theorem failedWord {statusCode : Word} (env : Environment p m eval sp err guard canary)
    (fields : Fields sp err regs)
    (frame : Eval.AfterRead regs m heap (child sp))
    (status : out = report heap (regs 16) statusCode)
    (k : Word) (fits : k.toNat + 8 ≤ 720) (gap : k.toNat + 8 ≤ 104 ∨ 600 ≤ k.toNat) :
    readLE out (sp + k) 8 = readLE m (sp + k) 8 := by
  have safe : regs 16 ≠ 0 → DisjointRead (regs 16) 4 (sp + k) 8 := by
    rw [fields.2]
    intro nz
    simpa using (env.status nz).2.1.field k.toNat 8 fits
  have low := (readerApart sp).field k.toNat 8 fits
  have high := (child_apart sp).field k.toNat 8 fits
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at low high
  rw [status, Eval.statusRead safe, frame _ _ low high]
  have original := env.resultWord fields k fits gap
  change readLE (report (Eval.pending regs m) (regs 16) 0) (sp + k) 8 = _ at original
  rwa [Eval.statusRead safe] at original

/-- A failed second interpreter call preserves its caller's two stack
headers, saved registers and reads outside the three frames and status. -/
theorem failureFrame {code : Word} (env : Environment p m eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (intact : Intact r sp canary m s.mem)
    (failed : Eval.Failed code s.regs s.mem (child sp) t) :
    Stacks sp t.mem ∧ Saved t.mem sp canary r ∧
    ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
      readLE t.mem a n = readLE m a n := by
  obtain ⟨_, _, _, _, _, _, _, data, err, _⟩ := call
  obtain ⟨_, _, _, heap, frame, status⟩ := failed
  obtain ⟨prior, headers, saved⟩ := intact
  have fields : Fields sp (r 15) s.regs := ⟨.inr data, err⟩
  have same := failedWord (env.after prior) fields frame status
  refine ⟨headers.after ?_, saved.after ?_, ?_⟩
  · exact fun k _ hi => same k (by omega) (.inl hi)
  · exact fun k lo hi => same k hi (.inr lo)
  · intro a n safe lower
    have clear := fields.outside safe
    rw [status, Eval.statusRead clear.2.2, frame _ _ lower safe.2.1,
      Eval.pending_read _ clear, prior _ _ safe]

/-- An operation-count error leaves the verifier's headers, saved
registers and external memory intact apart from the status store. -/
theorem countFrame (env : Environment p m eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (intact : Intact r sp canary m s.mem)
    (failed : Eval.OverCount s.regs s.mem (child sp) t) :
    Stacks sp t.mem ∧ Saved t.mem sp canary r ∧
    ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
      readLE t.mem a n = readLE m a n :=
  failureFrame (code := 6) env call intact failed

end BtcLean.Impl.ISA.RV64.Verify
