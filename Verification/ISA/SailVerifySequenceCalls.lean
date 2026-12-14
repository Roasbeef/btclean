import SailVerifySequencePath
import BtcLean.Impl.ISA.RV64.EvalPayloadSequence
import BtcLean.Impl.ISA.RV64.VerifySequenceSpend

/-!
  # The RV64 verifier's fills and interpreter calls

  Flatten the checked prefixes and suffixes on either side of each
  request. The concrete answer is kept as an explicit service edge.
  One-byte copies retire all the way through in the client.

  Checked claims:
  * Each of the verifier's zero fills contributes exactly one response.
  * Both allocation sites and both transfer modes in the initial
    insertion belong to the same path as the reader's allocation.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open VerifySequencePool (Images permissions respond)
open Eval.Payload

variable {s t : State} {sp link size src dst fresh ptr buf base : Word} {n : Nat}
  {live : Word → Prop}

/-- The concrete fills preserve the checked prefixes, destinations
and responses of the verifier in call order. -/
theorem fills {targets : List Word}
    (run : Memset.Via permissions VerifyWitness.fill respond targets s t) : Across s t := by
  induction targets generalizing s with
  | nil => exact checked run
  | cons _ _ ih =>
    obtain ⟨call, back, path, req, _, reply, _, more⟩ := run
    exact ((checked path).tail (.inr ⟨reply, .inr (.inr (.inl req))⟩)).trans (ih more)

/-- Each checked allocation reaches operator new and continues from
the exact state returned by the pool. -/
theorem allocate
    (run : Eval.Numeric.ViaNew permissions live respond coreRV64OperatorNewBase
      link sp size ptr s t) : Across s t := by
  obtain ⟨call, back, path, pc, _, _, _, _, _, reply, _, _, rest⟩ := run
  exact ((checked path).tail (.inr ⟨reply, .inl pc⟩)).trans (checked rest)

/-- The resolved memmove is one explicit response at the end of
the checked path to the library entry. -/
theorem bulk
    (run : Memmove.Via permissions live respond 0x5300 link sp src dst n s t) : Across s t := by
  obtain ⟨call, path, req, _, _, _, _, reply, _⟩ := run
  exact (checked path).tail (.inr ⟨reply, .inr (.inr (.inr ⟨_, _, req⟩))⟩)

/-- The linked copy helper either copies one byte itself or crosses
the resolved import once. -/
theorem transfer
    (run : StackCopy.ViaCopy permissions live respond base 0x5300 sp buf ptr n s t) :
    Across s t := by
  unfold StackCopy.ViaCopy at run
  split at run
  · exact checked run
  exact bulk run

/-- The spare-slot branch also executes its post-copy continuation. -/
theorem spareCopy
    (run : Spare.ViaCopy permissions live respond base 0x5300 sp buf ptr n s t) :
    Across s t := by
  unfold Spare.ViaCopy at run
  split at run
  · exact checked run
  obtain ⟨back, reply, more⟩ := run
  exact (bulk reply).trans (checked more)

/-- Both allocations and the initial push's copy path precede the
actual checked helper return. -/
theorem insertion
    (run : Insertion permissions live respond coreRV64EvalScriptBase 0x5300
      sp buf fresh ptr n s t) : Across s t := by
  obtain ⟨_, _, ⟨_, ⟨_, array, payload⟩, copy⟩, path, _, last⟩ := run
  exact (allocate array).trans ((allocate payload).trans
    ((transfer copy).trans (checked (path.tail last))))

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.insertion
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.fills

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence
