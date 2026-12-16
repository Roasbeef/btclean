import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseReturn
import BtcLean.Impl.ISA.Spend.KeyHashFailedParse

/-!
  # One malformed matching key and the RV64 verifier return

  The hash comparison passes. The checker rejects the tag or length
  before signature verification, and the verifier reads a false item.
  All service replies and both returns remain part of the statement.

  Checked claims:
  * The selected scriptCheck and the checked RV64 return are both false.
  * The caller sees a zero return register and error two.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open BtcLean.Script (scriptCheck)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All admitted replies lead from the original pushes through the
interpreter return to a verifier decision with error two. -/
def BadShapeRejects (sig hash signature key : List UInt8) (verdict : Bool) : Prop :=
  CheckSigThrough sig hash signature key fun ptr address array s =>
    ∃ t, FalseEval hash signature key ptr address array s t ∧
      Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4 [] t
        (fun w => w.pc = regs 1 ∧ GetOp.Restored regs w.regs ∧
          w.regs 10 = (if verdict then 1 else 0) ∧
          (readLE w.mem 0x4000 4).truncate 32 = 2 ∧ Keeps live (storeLE 4 t.mem 0x4000 2) w.mem)

/-- For the selected input and coin with flags clear, a matching
public key with an invalid tag or length makes both Script and
the linked RV64 verifier return false. -/
theorem rejectBadShape {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {signature key : Script.Token} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    scriptCheck .none coins i tx = false ∧
      BadShapeRejects input.scriptSig.code.val hash signature.data key.data
        (scriptCheck .none coins i tx) := by
  have verdict := Spend.scriptCheck_failedParse ordered selected spent seq pk size
    (.inl (Spend.keyParses_of_bad_shape bad))
  refine ⟨verdict, ?_⟩
  rw [verdict]
  apply (rejectKeyEval seq pk size same bad).extend
  rintro ptr address array s _ ⟨t, exit⟩
  exact ⟨t, exit, exit.finish size⟩

/-- A rejected key has a checked execution through the final array
release and the public return with error two and zero in a0. -/
theorem BadShapeRejects.witness {sig : List UInt8}
    (h : BadShapeRejects sig hash signature key false) :
    ∃ ptr address array s t start back out,
      FalseEval hash signature key ptr address array s t ∧
      CheckedTrace permissions t start ∧ start.pc = coreRV64VerifyScriptBase + 380 ∧
      Verify.StackDeleted permissions live respond coreRV64VerifyScriptBase sp array 4 []
        start back ∧
      Returns permissions back (· = out) ∧ out.pc = 0x6200 ∧ GetOp.Restored regs out.regs ∧
      out.regs 10 = 0 ∧ (readLE out.mem 0x4000 4).truncate 32 = 2 ∧
      Keeps live (storeLE 4 t.mem 0x4000 2) out.mem := by
  obtain ⟨ptr, address, array, s, t, eval, start, back, path, entry, deleted, before, out,
    trace, dec, last, pc, restored, result, status, kept⟩ := CheckSigThrough.witness h
  exact ⟨ptr, address, array, s, t, start, back, out, eval, path, entry, deleted,
    ⟨before, out, trace, dec, last, rfl⟩, pc, restored, result, status, kept⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
