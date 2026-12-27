import BtcLean.Consensus.Header.Timestamp
import BtcLean.Impl.ISA.RV64.Chain.PowVerdict

/-!
  # The decision of btcd's CheckBlockHeaderSanity

  The function checks the proof of work and then the time. It reads the clock
  only if the first check passes.

  Checked claims:
  * `sanityVerdict_iff`: if the clock shows one time, no error means that the
    header meets the proof-of-work rule and the rule about times in the future.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus

/-- The code of the error, if there is one. The clock shows one of the
`times`. Code 6 is ErrTimeTooNew. -/
inductive SanityVerdict (limit : Int) (h : BlockHeader) (check : Bool) (times : Nat → Prop) :
    Option Nat → Prop
  /-- The proof of work is not valid. -/
  | pow (c : Nat) (bad : powVerdict limit h check = some c) :
    SanityVerdict limit h check times (some c)
  /-- The time decides. -/
  | time (now : Nat) (good : powVerdict limit h check = none) (shown : times now) :
    SanityVerdict limit h check times (if now + 7200 < h.time.toNat then some 6 else none)

variable {p : PowParams} {h : BlockHeader} {now : Nat}

/-- No error means that the header meets both rules. -/
theorem sanityVerdict_iff (limit : p.powLimit < 2 ^ 256) :
    SanityVerdict p.powLimit h true (· = now) none ↔
      p.checkProofOfWork h.hash h.bits = true ∧ futureTimeRule.Holds (now, h) := by
  rw [← powVerdict_eq_none_iff limit, futureTimeRule_holds_iff]
  constructor
  · intro verdict
    generalize eq : (none : Option Nat) = e at verdict
    cases verdict with
    | pow c bad => cases eq
    | time now good shown =>
      subst shown
      have soon : ¬now + 7200 < h.time.toNat := fun late => by
        rw [ite_eq_left late] at eq
        cases eq
      exact ⟨good.trans eq, soon⟩
  · rintro ⟨good, soon⟩
    have := SanityVerdict.time (times := (· = now)) now good rfl
    rwa [ite_eq_right soon] at this

end BtcLean.Impl.ISA.RV64.Chain
