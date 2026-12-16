import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterTrailerCalls
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputsWitness

/-!
  # RV64 copies the saved method without masking

  The +726 path recovers the full eight-bit value from the
  saved argument. The low four bytes of the store include the
  input-selection bit when set.

  Checked claims:
  * The measured argument slot leads to the actual +740 link.
  * Its four-byte copy encodes the original method.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

open private narrow from BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterVersion
open private unchanged from BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterTrailerCalls

/-- The caller reloads the original method, stores its low four
bytes at offset 128 and calls Write with that exact pointer. -/
theorem tagCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (ctx : r 20 = context)
    (full : readLE m (hashFrame + 48) 8 = word method.toNat) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 726, r, m⟩
      (TrailerCall r (coreRV64SignatureHashBase + 740) (hashFrame + 128)
        (storeLE 4 m (hashFrame + 128) (word method.toNat))) := by
  rv_window mapped ex
  rw [top, ctx, full]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as written with []
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

/-- Reading the copy supplies the zero-extended 32-bit method. -/
theorem tagCopy (m : Memory) (method : UInt8) :
    readLE (storeLE 4 m (hashFrame + 128) (word method.toNat)) (hashFrame + 128) 4 =
      method.toUInt32.toBitVec.zeroExtend 64 := by
  rw [← narrow (storeLE 4 m _ _), readLE_store32]
  apply congrArg (BitVec.zeroExtend 64)
  apply BitVec.eq_of_toNat_eq
  simp [word]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
