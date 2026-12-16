import BtcLean.Impl.ISA.X86.EngineWitnessSigningSequenceExit
import BtcLean.Impl.ISA.X86.ExecuteSigningAnyoneStore

/-!
  # Both signing slices at the serialization boundary

  Checked claims:
  * The selected pointer and remaining capacity follow from
    the latest stores. Both slices agree with the independent readers.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 1024

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

open BtcLean.Script.Sighash

/-- The old transaction length and capacity are narrowed together
only when the full method commits to the selected input alone. -/
abbrev SigningHeader (body : TxBody) (i : Nat) (method : UInt8) (m : Memory) (base : Word) : Prop :=
  SigningBody body m base
    (if anyoneCanPay method.toUInt32 then TxCopy.inputTable + word (8 * i) else TxCopy.inputTable)
    (if anyoneCanPay method.toUInt32 then 1 else word body.inputs.val.length)
    (if anyoneCanPay method.toUInt32 then word (body.inputs.val.length - i)
      else word body.inputs.val.length)
    (word (TxCopy.outputCount i body.outputs.val.length method.toUInt32))

/-- The working input header is exactly the full table or the
one-element table consumed by the independent signing reader. -/
theorem SigningHeader.inputSlice {base : Word} (h : SigningHeader body i method m base) :
    TxCopy.SigningSlice m (base + 8) i body.inputs.val.length method.toUInt32 := by
  refine ⟨h.inputs, ?_⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact h.length

/-- Every nonempty output slice still starts at the original table.
The count is the mode-specific length, including zero. -/
theorem SigningHeader.outputSlice {base : Word} (h : SigningHeader body i method m base)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i)) :
    TxCopy.OutputSlice m (base + 32) i body.outputs.val.length method.toUInt32 := by
  refine ⟨?_, ?_⟩
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact h.size
  intro pos
  have nonempty : body.outputs.val.length ≠ 0 := by
    intro zero
    have no : ¬ isSingle method.toUInt32 :=
      fun single => regular ⟨single, by omega⟩
    simp [TxCopy.outputCount, no, zero] at pos
  have dst := SigningBody.outputs h
  rw [CloneArray.address, ite_eq_right nonempty] at dst
  exact dst

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
