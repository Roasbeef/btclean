import BtcLean.Impl.ISA.TxTypeInfo
import BtcLean.Impl.ISA.RV64.EngineWitnessClonePublish
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningImages

/-!
  # The runtime types in the reached transaction copier

  Checked claims:
  * Both descriptors and their pointer types remain mapped in the helper.
  * Their sizes, pointer prefixes and element links agree with the
    four actual allocation arguments.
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

variable {h sig : List UInt8} {input : TxIn} {signature key : Script.Token}

/-- The two concrete Go record types include the size, pointer prefix,
alignment, kind and corresponding pointer-to-element relationship. -/
def CloneInfo (m : Memory) : Prop :=
  TxTypeInfo m btcdRV64TxInTypeBase btcdRV64TxInPointerTypeBase 96 72 ∧
  TxTypeInfo m btcdRV64TxOutTypeBase btcdRV64TxOutPointerTypeBase 32 16

/-- The linked type sizes supply the allocator's four actual strides. -/
theorem CloneInfo.sizes (facts : CloneInfo m) : CloneTypes m := by
  intro site
  cases site
  · exact facts.1.pointerSize
  · exact facts.2.pointerSize
  · exact facts.1.size
  · exact facts.2.size

/-- The installed signing images supply the preserved type and pointer descriptors. -/
theorem cloneInfoOfPlaced (placed : Segment.Installed heap signingImages)
    (keep : Core.Heap.Preserved live old 296 heap m) :
    CloneInfo m := by
  constructor
  · apply TxTypeInfo.rv64Input
    · exact keep.mapped (high (by decide) (by decide))
        (separate (by decide) (by decide) (by decide)) (placed.mapped (i := 6) rfl)
    exact keep.mapped (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (placed.mapped (i := 2) rfl)
  apply TxTypeInfo.rv64Output
  · exact keep.mapped (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (placed.mapped (i := 5) rfl)
  exact keep.mapped (high (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) (placed.mapped (i := 3) rfl)

/-- The type addresses loaded by the checked caller refer to the installed
records and pointer descriptors, through the same preserved memory. -/
theorem cloneInfo (valid : i < body.inputs.val.length) (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (keep : Core.Heap.Preserved live old 296 (verifierMemory body i input sig h) m) :
    CloneInfo m := by
  exact cloneInfoOfPlaced (signingPlaced valid fit unlock size input verifierFits) keep

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
