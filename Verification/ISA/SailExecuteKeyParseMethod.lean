import SailExecuteKeyParseEntry
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierEncoding

/-!
  # The last byte of the first input push

  Use the actual signature pointer to restrict the read to
  ordinary memory, including one-byte signature items.

  Checked claims:
  * The checked last-byte offset names a readable byte under
    the Sail memory policy.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (ram below)
open Tokenizer (sliceBase)
open EngineWitness.KeyHash (ParserEntry)

set_option maxRecDepth 65536

variable {m : Memory} {body : TxBody} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {a s t : State}

/-- The signature payload begins at most five bytes into the first
push. The nil case satisfies the same numeric upper bound. -/
theorem firstPayloadBound (cap : Nat) (op : UInt8) :
    (sliceBase 0xc000 0 cap op).toNat ≤ 0xc005 := by
  unfold sliceBase Tokenizer.payloadBase
  split
  · decide
  split
  · decide
  unfold Script.Token.lengthFieldSize
  split_ifs <;> decide

/-- The signature pointer and final-byte offset both come from the
same checked slice, which lies in ordinary RAM. -/
theorem methodAccess (entry : ParserEntry m body i sig h signature key a s t) :
    DataAccess ram.readable (t.regs 13 + (t.regs 14 + -1)) 1 := by
  obtain ⟨_, _, _, _, _, ptr, _, _⟩ := entry.path.args
  have bound := entry.sigBytes.2.2.2.2
  refine ⟨Nat.mod_one _, below ?_⟩
  rw [ptr, entry.receiver.context.call.signatureWords.1, entry.sigBytes.lastOffset.1,
    BitVec.toNat_add, word, BitVec.toNat_ofNat, List.length_dropLast]
  have := firstPayloadBound sig.length signature.opcode
  omega

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.firstPayloadBound
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.methodAccess

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
