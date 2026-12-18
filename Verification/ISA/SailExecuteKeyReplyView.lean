import SailExecuteKeyReplyReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierCapacity

/-!
  # The method and error words at the parser return

  Success with method zero is possible. Read the tag and object
  together with the method and retain the original signature,
  key and selected engine for the enclosing verifier.

  Checked claims:
  * Both original pushes and the selected transaction remain
    readable at the same return as the measured parser decision.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence keyHashLength keyParses signatureParses)
open EngineWitness.KeyHash (verifierFits transactionKept parserSP ParseIssue)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t u out y z : State} {method : UInt8}

/-- Read the initialized result words and saved input pointers
and lengths at the verifier's actual return address. -/
def ReplyView (z : State) (body : TxBody) (i : Nat)
    (signature key : Script.Token) (method : UInt8) : Prop :=
  let ok := keyParses key.data && signatureParses signature.data.dropLast
  let sp := z.regs 2
  let engine := readLE z.mem (sp + 232) 8
  z.pc = btcdRV64ParseBaseSigVerifierBase + 134 ∧ sp = parserSP ∧
  z.regs 10 = (if ok then method.toBitVec.zeroExtend 64 else 0) ∧
  z.regs 11 = (if ok then 0 else btcdRV64ErrorStringITabBase) ∧
  z.regs 12 = (if ok then 0 else btcdRV64ECDSAParseErrorBase) ∧
  ParseIssue z.mem ∧ signature.data.getLast? = some method ∧
  ShaReply.argument z.mem (readLE z.mem (sp + 184) 8) (readLE z.mem (sp + 192) 8) = key.data ∧
  ShaReply.argument z.mem (readLE z.mem (sp + 208) 8) (readLE z.mem (sp + 216) 8) =
    signature.data ∧
  engine = EngineWitness.window 0 ∧ readLE z.mem (engine + 152) 8 = 1 ∧
  Spend.TxFixture.BodyAt z.mem (engine + 8) i body

/-- The linked return preserves both original pushes and the
selected transaction. The returned error words distinguish a
parse failure from a successful parse with method zero. -/
theorem ParsePath.returned (path : ParsePath tx i input h signature key a s t u out method)
    (run : ParserReturn t y z method signature key)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    ReplyView z tx.body i signature key method := by
  have parser := path.entry.encoding.parser
  obtain ⟨pc, top, _, mem, value, tag, obj⟩ := run.1.regs
  have stack : z.regs 2 = parserSP := top
  obtain ⟨⟨kp, kl, _, sp, sl, _, vm⟩, _⟩ := run.1.caller parser.path
  obtain ⟨fixed, active⟩ := run.1.fixed parser
  have held := run.1.start.1
  have keep := parser.kept.trans held.kept
  rw [← mem] at keep
  have hold := transactionKept keep
  have tx := Spend.TxFixture.bodyAt bounds selected rfl (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits hold
  have ks := held.slice parser.keyBytes
  have ss := held.slice parser.sigBytes
  have keyLimit := ks.2.2.2.2
  have sigLimit := ss.2.2.2.2
  unfold ReplyView
  dsimp only
  rw [stack, kp, kl, sp, sl, vm, parser.engine]
  refine ⟨pc, rfl, value, tag, obj, run.1.issue, path.entry.encoding.last,
    ?_, ?_, rfl, active, fixed.moved tx hold⟩
  · rw [mem]
    exact ShaReply.reads ks.1 (by omega) ks.2.2.1
  rw [mem]
  exact ShaReply.reads ss.1 (by omega) ss.2.2.1

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ParsePath.returned

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
