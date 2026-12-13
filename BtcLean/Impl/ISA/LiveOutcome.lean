import BtcLean.Impl.ISA.LiveCursor

/-!
  # Results of Next with the Go barrier enabled

  Checked claims:
  * The full return word equals the presence of a parsed token.
  * A caller invariant on the live suffix can drive the linked scanner.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV

/-- The complete read result for a tokenizer without a preexisting error.
A rejected push installs an error. Exhaustion leaves the receiver alone. -/
def LiveOutcome (protect readable : Word → Prop) (m out : Memory)
    (tok data slot base hits flag tab : Word) (bytes : List UInt8) (pos cap : Nat)
    (value : Word) : Prop :=
  match Scan.read (bytes.drop pos) with
  | none => value = 0 ∧
    if pos < bytes.length then ∃ msg, Rejected protect readable m out tok tab msg
    else SameReceiver tok m out
  | some (token, rest) =>
    value = 1 ∧ Emitted m out tok data slot base hits flag bytes pos cap token rest

variable {protect readable : Word → Prop} {m out : Memory}
  {tok data slot base hits flag tab value : Word} {bytes : List UInt8} {pos cap : Nat}

/-- The entire return word is one exactly for a successful read and zero otherwise. -/
theorem LiveOutcome.result
    (ok : LiveOutcome protect readable m out tok data slot base hits flag tab bytes pos cap value) :
    value = if (Scan.read (bytes.drop pos)).isSome then 1 else 0 := by
  unfold LiveOutcome at ok
  cases h : Scan.read (bytes.drop pos) with
  | none => rw [h] at ok; exact ok.1
  | some pair => rw [h] at ok; exact ok.1

/-- The scanner may continue at the exact unread suffix on success.
A zero return stops the scan for either kind of unsuccessful call. -/
theorem LiveOutcome.report {ready : List UInt8 → Memory → Prop}
    (ok : LiveOutcome protect readable m out tok data slot base hits flag tab bytes pos cap value)
    (again : ∀ next, next ≤ bytes.length →
      LiveCursor out tok data slot base hits flag bytes next cap → ready (bytes.drop next) out) :
    Scan.Report ready (bytes.drop pos) out (tok + 40) base (value.truncate 8) := by
  unfold LiveOutcome at ok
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
