import SailExecuteKeyParsePath
import BtcLean.Impl.ISA.RV64.EngineWitnessParseRequest

/-!
  # The live key, shortened signature and method

  Read the key via the first two actual arguments and the
  remaining signature fields via the live stack pointer.

  Checked claims:
  * Both the key and saved signature prefix match the original
    two pushes, together with their full signing method.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (ParseRequest)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t u out : State}

/-- At the public-key service read the actual key slice, saved
signature prefix, 32-bit signing method and selected transaction. -/
def ParseView (out : State) (body : TxBody) (i : Nat)
    (signature key : Script.Token) (method : UInt8) : Prop :=
  let sp := out.regs 2
  let engine := readLE out.mem (sp + 136) 8
  ParseRequest out btcdRV64ECDSAPubKeyParsesBase btcdRV64ECDSAPubKeyParses
    (btcdRV64ParseBaseSigAndPubkeyBase + 252) key.data ∧
  ShaReply.argument out.mem (out.regs 10) (out.regs 11) = key.data ∧
  ShaReply.argument out.mem (readLE out.mem (sp + 112) 8) (readLE out.mem (sp + 48) 8) =
    signature.data.dropLast ∧
  (readLE out.mem (sp + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32 ∧
  signature.data.getLast? = some method ∧ engine = EngineWitness.window 0 ∧
  readLE out.mem (engine + 0) 4 = 0 ∧ Spend.TxFixture.BodyAt out.mem (engine + 8) i body

/-- The reached service has the original key and saved prefix, even
when the only signature byte selected the signing method. -/
theorem ParsePath.reads {method : UInt8}
    (path : ParsePath tx i input h signature key a s t u out method) :
    ParseView out tx.body i signature key method := by
  have req := path.entry.request
  have held := path.entry.path.held
  have sb := path.entry.sigBytes
  have keyLimit := path.entry.keyBytes.2.2.2.2
  have sigLimit := sb.2.2.2.2
  obtain ⟨_, _, _, _, _, ptr, len, _, engine, saved⟩ := held.saved
  unfold ParseView
  dsimp only
  rw [held.stack, ptr, len, engine]
  refine ⟨req, ShaReply.reads req.length (by omega) req.input, ?_, saved,
    path.entry.encoding.last, path.entry.encoding.parser.engine, ?_, path.entry.transaction⟩
  · refine ShaReply.reads sb.lastOffset.1 (by rw [List.length_dropLast]; omega) ?_
    intro j hj
    rw [List.getElem_dropLast]
    exact sb.2.2.1 _ _
  rw [path.entry.encoding.parser.engine]
  exact held.flags

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ParsePath.reads

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
