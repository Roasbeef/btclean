import SailVerifyKeyHashReturn

/-!
  # A mismatching key hash returns false in the paired RV64 client

  All four independent hash replies and every comparison reply
  remain in scope through the two checked returns. The witness
  keeps the same requests, digest, comparison and verifier result.

  Checked claims:
  * The original checked failure admits a paired failure return
    with the same caller and status.
  * A selected mismatch is false in both the public RV64 result
    and the clear-flags Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8}

/-- Every response reaches an actual paired interpreter and public
return after the comparison, with error eleven and a zero verdict. -/
def Rejected (sig hash signature key : List UInt8) : Prop :=
  ThroughOperands sig hash signature key fun ptr address array _ _ s =>
    ∃ out, RejectedAt hash signature key ptr address array s out

/-- Pair the actual two checked returns, preserving the response
choices and the original caller register and memory guarantees. -/
theorem liftReject (size : hash.length = 20) (run : Rejects sig hash signature key false) :
    Rejected sig hash signature key := by
  apply (liftOperands size run).extend
  rintro ptr address array fresh digest s images _ ⟨t, stop, decided, failed, cleanup⟩
  obtain ⟨path, atError⟩ := decision images decided
  obtain ⟨eval, ready⟩ := failure atError failed
  obtain ⟨start, back, trace, reached, frees, before, out, tail, decoded, step, pc, restored,
    value, status, kept⟩ := cleanup
  have stack : Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4
      [(ptr, signature), (address, key)] stop (· = out) :=
    ⟨start, back, trace, reached, frees, before, out, tail, decoded, step, rfl⟩
  exact ⟨out, t, stop, decided, path, failed, eval, stack,
    CoreSequence.cleanup ready .refl stack, pc, restored, value, status, kept⟩

/-- The same paired prefix, comparison and final returns witness a
public result at the original PC with restored registers and status. -/
theorem Rejected.witness (run : Rejected sig hash signature key) :
    ∃ ptr address array fresh x digest s out,
      Observed sig hash signature key ptr address array fresh x digest s ∧
      RejectedAt hash signature key ptr address array s out ∧
      MismatchExit hash signature key out ∧ out.pc = 0x6200 ∧
      GetOp.Restored regs out.regs ∧ out.regs 10 = 0 ∧
      (readLE out.mem 0x4000 4).truncate 32 = 11 := by
  obtain ⟨ptr, address, array, fresh, x, digest, s, observed, _, _, _, out, exit⟩ :=
    ThroughOperands.witness run
  exact ⟨ptr, address, array, fresh, x, digest, s, out, observed, exit, exit.exit⟩

/-- With two unlocking pushes, a mismatching key commitment yields
a paired rejection and the same selected clear-flags Script result. -/
theorem mismatch {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {sigToken keyToken : Script.Token} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 keyToken.data ≠ hash) :
    Script.scriptCheck .none coins i tx = false ∧
      Rejected input.scriptSig.code.val hash sigToken.data keyToken.data := by
  obtain ⟨verdict, run⟩ := reject ordered selected spent seq pk size different
  rw [verdict] at run
  exact ⟨verdict, liftReject size run⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.liftReject
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Rejected.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.mismatch

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
