import BtcLean.Impl.ISA.X86.VerifyUnlockScanArea

/-!
  # The reader's linked call and spill area

  The 88-byte reader frame plus its link stop at RSP. The local
  iterator and opcode are separate from the live sequence offset.

  Checked claims:
  * The reader preserves every other byte of the signing caller,
    including the original source, writer and active input offset.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

/-- Repeated reader calls may alter only the child frame with its link
and the parent region containing the two output slots. -/
def ScanFrame (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead (hashSP - 96) 96 a n → DisjointRead (hashSP + 156) 20 a n →
    readLE heap a n = readLE m a n

/-- Two reader invocations retain the same effect bound. -/
theorem ScanFrame.trans {final : Memory} (h : ScanFrame m heap) (tail : ScanFrame heap final) :
    ScanFrame m final :=
  fun a k lo hi => (tail a k lo hi).trans (h a k lo hi)

/-- The pushed link and the real reader return preserve all disjoint reads. -/
theorem ScanFrame.ofPreserved {link : Word}
    (h : scanArea.Preserved 88 (storeLE 8 m writerLink link) heap) :
    ScanFrame m heap := by
  intro a k lo hi
  exact (h a k ⟨lo.storeField 0 88 (by decide), hi.storeField 12 8 (by decide),
    hi.storeField 0 4 (by decide)⟩).trans ((lo.storeField 88 8 (by decide)).read_store _ _)

/-- All reader changes are inside the loop's permitted local frame. -/
theorem ScanFrame.loopFrame (h : ScanFrame m heap) : InputFrame m heap :=
  fun a k lo _ hi => h a k (lo.storeField 4072 96 (by decide)) (hi.storeField 84 20 (by decide))

/-- The receiver starts above the reader's changed bytes. -/
theorem ScanFrame.below (h : ScanFrame m heap) :
    Scan.Framed m heap (hashSP - 96) 272 := by
  intro a k gap
  exact h a k (by simpa using gap.storeField 0 96 (by decide))
    (gap.storeField 252 20 (by decide))

/-- The original script pointer, active record offset and saved receiver
survive every reader call. -/
theorem ScanFrame.slots (h : ScanFrame m heap) :
    readLE heap (hashSP + 8) 8 = readLE m (hashSP + 8) 8 ∧
    readLE heap (hashSP + 16) 8 = readLE m (hashSP + 16) 8 ∧
    readLE heap (hashSP + 56) 8 = readLE m (hashSP + 56) 8 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals apply h
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
