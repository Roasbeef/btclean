import BtcLean.Impl.ISA.Spend.KeyHashLegacyDispatchX86
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchInputs
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchHandler

/-!
  # The checked x86-64 signature result for either ECDSA verdict

  Checked claims:
  * The input key, signature prefix and actual digest fix the reply.
  * Four checked returns recover that reply at the original CHECKSIG handler.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old window)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8} {verdict : Bool}

/-- Continue the same dispatch through the measured primitive and the
four checked returns. The caller is the original input's CHECKSIG
handler and its result word is the independent verdict. -/
def XVerdictThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : X86.State → X86.State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  XDispatchThrough tx i input hash signature key method verdict fun j _ d =>
    ∃ e f, SelectorAt d e ∧ CryptoAt d e f ∧ CryptoAccess f ∧ CryptoReadback d f ∧
      CryptoInputs signature key f ∧ ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3)
        (f.regs 7) (f.regs 6) (f.regs 9) (f.regs 10) = verdict ∧ CryptoRequest f ∧
      ∀ scratch, ∃ r x s t z a, RemovalEntry r x j ∧ CryptoGrant scratch f s ∧
        CryptoReturned r s t ∧ t.regs 0 = parseBit verdict ∧
        CheckSigCall m sig hash signature key z a ∧ CheckSigCode a.mem ∧
        FromConstructor m i sig hash a.mem ∧ DispatchHandler a t signature ∧ next a t

/-- Successful parsing and the missing output give three actual
operands. Their measured equation supplies the verdict for every
admitted service reply, and the measured handler supplies the caller. -/
theorem XLegacyDispatch.reply {next : X86.State → X86.State → Prop}
    (path : XLegacyDispatch tx i input hash signature key method verdict)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (agrees : Ecdsa.verifyEncoded false key.data signature.data.dropLast
      Sighash.one.bytes = verdict)
    (more : let sig := input.scriptSig.code.val
            let m := verifierMemory tx.body i input sig hash
            ∀ {z a t : X86.State}, CheckSigCall m sig hash signature key z a →
              CheckSigCode a.mem → FromConstructor m i sig hash a.mem →
              DispatchHandler a t signature → t.regs 0 = parseBit verdict → next a t) :
    XVerdictThrough tx i input hash signature key method verdict next := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro orig firstCall caller mapped fixed ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, result,
    l, k, start, request, saved, images, earlier⟩
  refine ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, result,
    l, k, start, request, saved, images, ?_⟩
  intro scratch
  obtain ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, pattern,
    find, inputs, ask, later⟩ := earlier scratch
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, pattern,
    find, inputs, ask, ?_⟩
  intro second
  obtain ⟨alloc, scan, answer, path, mem, data, ret, removal, actual, hash, raw, hashAt,
    matching, arm, q, cut, req, reply⟩ := later second
  refine ⟨alloc, scan, answer, path, mem, data, ret, removal, actual, hash, raw, hashAt,
    matching, arm, q, cut, req, ?_⟩
  intro third
  obtain ⟨g, result, issued, returned, value, state, reached, _⟩ := reply third
  obtain ⟨e, early⟩ := reached.route
  obtain ⟨f, crypto⟩ := early.invoke reached
  obtain ⟨access, arguments⟩ := reached.operands early crypto returned invoke step route copy
    built back choice done entry.encoding.parser ok unlock
  have actual := arguments.inputs reached.call returned
    (reached.payloads invoke step route copy built back choice done entry.encoding.parser ok view
      unlock)
  have checked := (ScriptCrypto.verify_reads actual.1 actual.2.1 actual.2.2).trans agrees
  have measured := actual.request unlock reached early crypto access
  have before := reached.before find ask answer path removal hashAt cut req issued returned
  refine ⟨g, result, issued, returned, value, state, reached, e, f,
    early, crypto, access, arguments, actual, checked, measured, ?_⟩
  intro fourth
  obtain ⟨resume, proof⟩ := measured.grant fourth
  obtain ⟨handler, finished⟩ := proof.returns crypto early reached invoke
  have restored := finished.handler proof crypto early reached before invoke step call route
    copy built back choice done entry.encoding.parser caller
  have bit := finished.value.trans (proof.value.trans (congrArg parseBit checked))
  exact ⟨r, x, resume, handler, orig, firstCall, invoke, proof, finished, bit, caller,
    mapped, fixed, restored, more caller mapped fixed restored bit⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
