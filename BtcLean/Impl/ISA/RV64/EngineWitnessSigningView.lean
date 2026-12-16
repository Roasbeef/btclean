import BtcLean.Impl.ISA.RV64.ExecuteSigningAnyoneStore
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningSequenceExit

/-!
  # Both signing slices after the final input choice

  Checked claims:
  * The input header either preserves the full slice or points at
    the selected element with length one and the remaining capacity.
  * Neither choice changes either endpoint or the output fields.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

/-- The edited transaction header includes both effective slices and
their capacities, as well as the original version and lock time. -/
structure SigningView (body : TxBody) (i : Nat) (method : UInt8) (m : Memory) : Prop where
  /-- The version is the original low word. -/
  version : (readLE m (signingSP + 72) 4).truncate 32 = body.version.toBitVec
  /-- The input table is the full copy or the selected one-element slice. -/
  inputs : TxCopy.SigningSlice m (signingSP + 80) i body.inputs.val.length method.toUInt32
  /-- The capacity is measured from the effective slice start. -/
  capacity : readLE m (signingSP + 96) 8 =
    word (if anyoneCanPay method.toUInt32 then body.inputs.val.length - i
      else body.inputs.val.length)
  /-- The output prefix has not changed. -/
  outputs : TxCopy.OutputSlice m (signingSP + 104) i body.outputs.val.length method.toUInt32
  /-- The output table still has its original capacity. -/
  room : readLE m (signingSP + 120) 8 = word body.outputs.val.length
  /-- The lock time remains the original low word. -/
  lock : (readLE m (signingSP + 128) 4).truncate 32 = body.lockTime.toBitVec

/-- Without ANYONECANPAY the original slice already meets the specification. -/
theorem SigningHeader.full (header : SigningHeader body i method m)
    (allInputs : ¬anyoneCanPay method.toUInt32) :
    SigningView body i method m := by
  refine ⟨header.version, ?_, ?_, header.outputs, header.room, header.lock⟩
  · simp only [TxCopy.SigningSlice, ite_eq_right allInputs]
    exact ⟨header.inputs, header.count⟩
  rw [ite_eq_right allInputs]
  exact header.capacity

/-- The three actual header stores install the selected pointer and
its capacity, retaining both four-byte fields and the output slice. -/
theorem SigningHeader.one (header : SigningHeader body i method m)
    (only : anyoneCanPay method.toUInt32) :
    SigningView body i method (signingOne m signingSP
      (TxCopy.inputTable + word (8 * i)) (word (body.inputs.val.length - i))) := by
  obtain ⟨v, _, _, _, ⟨size, dst⟩, room, lock⟩ := header
  constructor
  all_goals
    simp (disch := decide) only [TxCopy.SigningSlice, TxCopy.OutputSlice, signingOne,
      BitVec.add_assoc, BitVec.reduceAdd, DisjointRead.read_field, ite_eq_left only]
  exacts [v, ⟨Scan.read_eight _ _ _, Scan.read_eight _ _ _⟩, Scan.read_eight _ _ _,
    ⟨size, dst⟩, room, lock]

/-- The three writes preserve all caller slots outside the working
transaction, including the saved script pointer in the gap. -/
theorem signingOne_kept {addr cap : Word} :
    SigningFrame m (signingOne m signingSP addr cap) :=
  ⟨fun _ _ _ gap => signingOne_frame _ _ (gap.storeField 8 24 (by decide)),
    signingOne_frame _ _ (separate (by decide) (by decide) (by decide))⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
