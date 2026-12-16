import BtcLean.Impl.ISA.X86.VerifyUnlockAllRejection
import BtcLean.Impl.ISA.Spend.LegacyHashAllRejected

/-!
  # The two parser failures after ordinary signature hashing

  The first example has a valid generator key but no bytes before
  the signature method. The second supplies a parseable signature
  and a compressed key that fails SEC1 parsing. Each example selects
  the third input with its own matched output commitment.

  Checked claims:
  * The empty DER route returns zero and status two after successful key parsing.
  * The failed SEC1 route returns the same status with a parseable signature.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u t d ctor back call s r y : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {size : hash.length = 20} {choices : LegacyScratch} {block : BtcLean.Block}
  {encode : Point → Vector UInt8 64}
  {sign pub : Script.Token} {coins : List Coin} {ok : Bool}

open Spend.LegacyHashExample

/-- The fixture's third input rejects both in Script and at the actual
public return for every writer scratch family. -/
def RejectedAllExample (encode : Point → Vector UInt8 64) (f : Fixture) : Prop :=
  Script.scriptCheck .none (List.replicate 3 f.coin) 2 f.tx = false ∧
    RejectsAll encode f.tx 2 f.input f.coin f.hash f.signature f.key false ∧
    ∀ choices, ∃ out,
      AllRejection encode f.tx 2 f.input f.coin f.hash f.signature.data f.key.data choices out ∧
      out.pc = 0x5000 ∧ GetOp.Restored registers out.regs ∧
      out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2

/-- The measured failure in a three-input fixture suffices for a
concrete checked return with restored caller registers. -/
theorem rejectedAllExample (encode : Point → Vector UInt8 64) {f : Fixture}
    (fields : RejectFields f) : RejectedAllExample encode f := by
  obtain ⟨⟨block, weight, member⟩, length, last, bad⟩ := fields
  obtain ⟨failed, path⟩ := rejectAll_of_weight (coins := List.replicate 3 f.coin)
    encode weight member length.symm f.selected (by rfl) f.seq f.pk f.size f.same
    f.good last bad
  rw [failed] at path
  refine ⟨failed, path, ?_⟩
  intro choices
  obtain ⟨out, returned⟩ := path.witness choices
  exact ⟨out, returned, returned.result.1, returned.restored.2, returned.result.2⟩

/-- The valid generator key reaches the DER initializer before
the method-only signature causes public rejection. -/
theorem emptyAllRejected (encode : Point → Vector UInt8 64) :
    Spend.keyParses emptyAll.key.data = true ∧ emptyAll.signature.data.dropLast = [] ∧
      RejectedAllExample encode emptyAll :=
  ⟨emptyAll_fields.1, emptyAll_fields.2.1, rejectedAllExample encode emptyAll_fields.2.2⟩

/-- A failed compressed SEC1 key rejects before processing the
parseable signature body. -/
theorem failedKeyAllRejected (encode : Point → Vector UInt8 64) :
    Spend.keyParses failedKeyAll.key.data = false ∧
      Spend.signatureParses failedKeyAll.signature.data.dropLast = true ∧
      RejectedAllExample encode failedKeyAll :=
  ⟨failedKeyAll_fields.1, failedKeyAll_fields.2.1, rejectedAllExample encode
    failedKeyAll_fields.2.2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
