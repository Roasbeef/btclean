import BtcLean.Impl.ISA.RV64.EngineWitnessEqualDispatch
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualCode

/-!
  # The linked RV64 comparison entry with all callees installed

  Checked claims:
  * The guard, handlers, comparison and failure data are present
    when the selected input reaches opcodeEqualVerify.
  * Extending this run keeps the same entry and every preceding
    primitive response.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q z : State} {x : Word}


/-- The selected caller, all three primitive replies and the reached
comparison call share one initial layout and one continuation. -/
def EqualThroughIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  HashThroughIn m i sig h signature key fun c =>
    ∃ t z w v, AfterPublication m i sig h signature key c t ∧
      ReadyHash m i sig h signature key t z ∧ PushedHash m i sig h signature key z w ∧
      EqualCall m i sig h signature key w v ∧ EqualCode v.mem ∧
      readLE v.mem (0x6000 + 16) 8 = 0x7000 ∧ post v

/-- The same checkpoint in the original zero-filled caller. -/
def EqualThrough (i count : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  EqualThroughIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key post

/-- Any checked continuation starting at the reached handler
extends this same run under the same primitive choices. -/
theorem EqualThroughIn.continueWith {initial : Memory} {P Q : State → Prop}
    (reach : EqualThroughIn initial i sig h signature key P)
    (step : ∀ w v,
      EqualCall initial
        i sig h signature key w v →
      EqualCode v.mem → readLE v.mem (0x6000 + 16) 8 = 0x7000 → P v → Q v) :
    EqualThroughIn initial i sig h signature key Q := by
  apply HashThroughIn.continueWith reach
  rintro _ _ _ _ ⟨t, z, w, v, placed, ready, pushed, call, loaded, guard, prior⟩
  exact ⟨t, z, w, v, placed, ready, pushed, call, loaded, guard,
    step w v call loaded guard prior⟩

/-- The original caller specializes this continuation to its initial memory. -/
theorem EqualThrough.continueWith {P Q : State → Prop}
    (reach : EqualThrough i count sig h signature key P)
    (step : ∀ w v,
      EqualCall (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
        i sig h signature key w v →
      EqualCode v.mem → readLE v.mem (0x6000 + 16) 8 = 0x7000 → P v → Q v) :
    EqualThrough i count sig h signature key Q :=
  EqualThroughIn.continueWith reach step

/-- The checked comparison entry retains its actual guard, linked
code and static data for every selected two-push caller. -/
theorem equalLoadedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    EqualThroughIn initial i sig h signature key (fun _ => True) := by
  apply HashThroughIn.continueWith (equalDispatchIn valid fit unlock size ok)
  rintro _ _ _ _ ⟨t, z, w, v, placed, ready, pushed, call⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _⟩ := id call
  have kept := entry.2.2.kept
  exact ⟨t, z, w, v, placed, ready, pushed, call, (equalCodeIn ok).after kept,
    (kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
      (DigestLayout.guardIn ok), trivial⟩

/-- The original caller specializes this path to its initial memory. -/
theorem equalLoaded (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualThrough i count sig h signature key (fun _ => True) :=
  equalLoadedIn valid fit unlock size (stock valid fit unlock size)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
