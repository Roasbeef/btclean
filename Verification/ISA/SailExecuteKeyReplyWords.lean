import SailExecuteKeyReplyWitness

/-!
  # The linked parser result and independent failed-parse test

  Read all three returned words, since the method alone does
  not identify a failed parse. A tag from the failed path
  already determines the independent ECDSA result.

  Checked claims:
  * The return gives either the exact method or the linked error.
  * A nonzero error tag implies rejection for every digest.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (keyParses signatureParses)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {t y z : State} {method : UInt8}

/-- A nonzero error tag at the actual parser return implies
rejection by the independent encoded ECDSA test for every digest. -/
theorem ReplyRun.rejected {first second third left right keyScratch sigScratch : Memory}
    (run : ReplyRun tx coins i input coin h signature key
      first second third left right keyScratch sigScratch t y z method)
    (failed : z.regs 11 ≠ 0) (digest : List UInt8) :
    BtcLean.Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, back⟩ := run
  exact back.1.rejected failed digest

/-- The actual three return words at the caller distinguish
parser success from the selected error interface. -/
def ReplyWords (z : State) (ok : Bool) (method : UInt8) : Prop :=
  z.pc = btcdRV64ParseBaseSigVerifierBase + 134 ∧
  if ok then z.regs 10 = method.toBitVec.zeroExtend 64 ∧ z.regs 11 = 0 ∧ z.regs 12 = 0
  else z.regs 10 = 0 ∧ z.regs 11 = btcdRV64ErrorStringITabBase ∧
    z.regs 12 = btcdRV64ECDSAParseErrorBase

/-- The return words read at +134 select either the original
method or the loaded error interface according to both parsers. -/
theorem ReplyView.words {body : TxBody} (view : ReplyView z body i signature key method) :
    ReplyWords z (keyParses key.data && signatureParses signature.data.dropLast) method := by
  obtain ⟨pc, _, value, tag, obj, _⟩ := view
  refine ⟨pc, ?_⟩
  split <;> rename_i ok
  · rw [ite_eq_left ok] at value tag obj
    exact ⟨value, tag, obj⟩
  rw [ite_eq_right ok] at value tag obj
  exact ⟨value, tag, obj⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ReplyRun.rejected
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ReplyView.words

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
