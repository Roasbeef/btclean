import BtcLean.Impl.ISA.RV64.P2SHBytes

/-!
  # The RV64 P2SH predicate on 23-byte candidates

  The linked predicate examines the two prefix bytes and the last
  opcode. A mismatch at either prefix byte branches to the false exit.

  Checked claims:
  * Both storage modes compute the same Boolean from the three loads.
  * The inputs of the guard check and return survive all comparisons.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.P2SH

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- The three bytes checked by the linked predicate. -/
def matchesBytes (m : Memory) (data : Word) : Bool :=
  decide (readLE m data 1 = 169) && decide (readLE m (data + 1) 1 = 20) &&
    decide (readLE m (data + 22) 1 = 135)

/-- An early mismatch goes to the instruction setting a0 to zero.
The final comparison goes straight to the guard test with a0 set. -/
def Answer (base sp guard : Word) (r : Nat → Word) (m : Memory) (ok : Bool) (t : State) : Prop :=
  t.mem = m ∧ Live r t.regs sp guard ∧ ((t.pc = base + 32 ∧ ok = false) ∨
    (t.pc = base + 34 ∧ t.regs 10 = if ok then 1 else 0))

/-- From either candidate entry the linked checks yield the
conjunction of the three byte comparisons with memory unchanged. -/
theorem inspect {pc : Word} (mapped : Text.Mapped base coreRV64IsPayToScriptHash m)
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size)
    (live : Live r regs sp guard)
    (layout : (pc = base + 98 ∧ regs 10 = data) ∨
      (pc = base + 58 ∧ readLE m (regs 10) 8 = data ∧ DataAccess p.readable (regs 10) 8))
    (read : Span p.readable data 23) :
    CheckedArrives p ⟨pc, regs, m⟩ (Answer base sp guard r m (matchesBytes m data)) := by
  have access : DataAccess p.readable data 1 :=
    ⟨Nat.mod_one _, by simpa using read.field 0 1 (by decide)⟩
  have first : CheckedArrives p ⟨pc, regs, m⟩ (fun t =>
      t.pc = (if readLE m data 1 = 169 then base + 72 else base + 32) ∧
      t.mem = m ∧ Live r t.regs sp guard ∧ t.regs 10 = data) := by
    rcases layout with ⟨rfl, ptr⟩ | ⟨rfl, ptr, field⟩
    · exact inlineFirst mapped ex live ptr access
    · exact externalFirst mapped ex live ptr field access
  obtain ⟨⟨dest, rs, out⟩, path, addr, same, held, ptr⟩ := first
  dsimp only at addr same held ptr
  subst dest out
  by_cases start : readLE m data 1 = 169
  case neg =>
    rw [ite_eq_right start] at path
    exact ⟨_, path, rfl, held, .inl ⟨rfl, by
      simp only [matchesBytes, start, decide_false, Bool.false_and]⟩⟩
  rw [ite_eq_left start] at path
  obtain ⟨⟨loc, next, mem⟩, step, target, same, keep, bytesAt⟩ :=
    pushLength mapped ex held ptr ⟨Nat.mod_one _, read.field 1 1 (by decide)⟩
  dsimp only at target same keep bytesAt
  subst loc mem
  by_cases size : readLE m (data + 1) 1 = 20
  case neg =>
    rw [ite_eq_right size] at step
    exact ⟨_, path.trans step, rfl, keep, .inl ⟨rfl, by
      simp only [matchesBytes, size, decide_false, Bool.and_false, Bool.false_and]⟩⟩
  rw [ite_eq_left size] at step
  obtain ⟨t, last, atExit, heap, liveAt, value⟩ :=
    checkLast mapped ex keep bytesAt ⟨Nat.mod_one _, read.field 22 1 (by decide)⟩
  refine ⟨t, path.trans (step.trans last), heap, liveAt, .inr ⟨atExit, ?_⟩⟩
  simpa only [matchesBytes, start, size, decide_true, Bool.true_and, decide_eq_true_eq] using value

end BtcLean.Impl.ISA.RV64.Verify.P2SH
