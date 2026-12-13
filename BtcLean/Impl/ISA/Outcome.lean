import BtcLean.Impl.ISA.Rejected
import BtcLean.Impl.ISA.Scan

/-!
  # The result of one tokenizer call

  A stopped call and a failed attempt both return zero. Only a failed
  attempt constructs an error. A successful call reports a whole token
  and leaves the cursor at the first byte of the following suffix.

  Checked claims:
  * An exhausted represented script is stopped.
  * The Boolean result equals the presence of a token in the Lean read.
  * A caller invariant on every represented suffix yields the scanner's
    low byte, opcode field and next iteration invariant.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView Stopped signed32)

/-- The complete read result for a tokenizer without a preexisting error.
A rejected push installs an error. Exhaustion leaves the receiver alone. -/
def Outcome (protect readable : Word → Prop) (m out : Memory)
    (tok data slot base hits flag tab : Word) (bytes : List UInt8) (pos cap : Nat)
    (value : Word) : Prop :=
  match Scan.read (bytes.drop pos) with
  | none => value = 0 ∧
    if pos < bytes.length then ∃ msg, Rejected protect readable m out tok tab msg
    else SameReceiver tok m out
  | some (token, rest) =>
    value = 1 ∧ Published m out tok data slot base hits flag bytes pos cap token rest

variable {protect readable : Word → Prop} {m out : Memory}
  {tok data slot base hits flag tab value : Word} {bytes : List UInt8} {pos cap : Nat}

/-- The signed length check stops a tokenizer whose cursor is at or
past the end of a represented script. -/
theorem stopped_at_end (view : ScriptView m tok data bytes pos)
    (bound : bytes.length < 2 ^ 31) (done : bytes.length ≤ pos) : Stopped m tok := by
  have len : signed32 (readLE m (tok + 8) 8) = (bytes.length : Int) := by
    rw [view.size, signed32, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
      ← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  right
  rw [len, view.cursor]
  omega

/-- On a nonempty suffix the scanner calls the independent Lean token
reader on the byte at the cursor and the entire tail. -/
theorem read_at (lt : pos < bytes.length) :
    Scan.read (bytes.drop pos) = Script.Token.read bytes[pos] (bytes.drop (pos + 1)) := by
  rw [List.drop_eq_getElem_cons lt, Scan.read]

/-- The entire return word is one exactly for a successful read and zero otherwise. -/
theorem Outcome.result
    (ok : Outcome protect readable m out tok data slot base hits flag tab bytes pos cap value) :
    value = if (Scan.read (bytes.drop pos)).isSome then 1 else 0 := by
  unfold Outcome at ok
  cases h : Scan.read (bytes.drop pos) with
  | none => rw [h] at ok; exact ok.1
  | some pair => rw [h] at ok; exact ok.1

/-- The scanner may continue at the exact unread suffix on success.
A zero return stops the scan for either kind of unsuccessful call. -/
theorem Outcome.report {ready : List UInt8 → Memory → Prop}
    (ok : Outcome protect readable m out tok data slot base hits flag tab bytes pos cap value)
    (again : ∀ next, next ≤ bytes.length →
      Input out tok data slot base hits flag bytes next cap → ready (bytes.drop next) out) :
    Scan.Report ready (bytes.drop pos) out (tok + 40) base (value.truncate 8) := by
  unfold Outcome at ok
  unfold Scan.Report
  cases h : Scan.read (bytes.drop pos) with
  | none =>
    rw [h] at ok
    rw [ok.1]
    rfl
  | some pair =>
    obtain ⟨token, rest⟩ := pair
    rw [h] at ok
    obtain ⟨one, _, suffix, input, _, ptr, _⟩ := ok
    refine ⟨by rw [one]; rfl, ptr, ?_⟩
    rw [suffix]
    exact again _ (Nat.sub_le ..) input

end BtcLean.Impl.ISA.Tokenizer
