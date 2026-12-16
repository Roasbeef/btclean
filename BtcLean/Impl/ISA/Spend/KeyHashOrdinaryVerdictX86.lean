import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryDispatchX86

/-!
  # The measured x86-64 ordinary ECDSA verdict

  Checked claims:
  * The three operands are read from the selected verifier and the ordinary signing return.
  * Each admitted reply reaches the original handler under all prior scratch choices.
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

/-- The actual three input slices agree with the measured Script
operands and the independently computed transaction digest. -/
def OrdinaryInputs (tx : Tx) (i : Nat) (hash : List UInt8) (signature key : Token)
    (method : UInt8) (f : X86.State) : Prop :=
  ShaReply.argument f.mem (f.regs 0) (f.regs 3) = key.data ∧
  ShaReply.argument f.mem (f.regs 7) (f.regs 6) = signature.data.dropLast ∧
  ShaReply.argument f.mem (f.regs 9) (f.regs 10) =
    (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).val

/-- The same signer, checked calls, ECDSA response and four returns
supply the handler and decision at the public continuation. -/
def XOrdinaryVerdictThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : X86.State → X86.State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  XSignerThrough tx i input hash signature key method verdict fun j y =>
    ∃ d e f, DispatchAt j y d ∧ SelectorAt d e ∧ CryptoAt d e f ∧
      CryptoAccess f ∧ CryptoReadback d f ∧ OrdinaryInputs tx i hash signature key method f ∧
      ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3)
        (f.regs 7) (f.regs 6) (f.regs 9) (f.regs 10) = verdict ∧ CryptoRequest f ∧
      ∀ scratch, ∃ r x s t z a, RemovalEntry r x j ∧ CryptoGrant scratch f s ∧
        CryptoReturned r s t ∧ t.regs 0 = parseBit verdict ∧
        CheckSigCall m sig hash signature key z a ∧ CheckSigCode a.mem ∧
        FromConstructor m i sig hash a.mem ∧ DispatchHandler a t signature ∧ next a t

/-- Under every stack choice the reply to the measured key,
signature and digest agrees with the same independent decision. -/
theorem XLegacySigner.reply {next : X86.State → X86.State → Prop}
    (path : XLegacySigner tx i input hash signature key method verdict)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (valid : i < tx.body.inputs.val.length) (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (size : hash.length = 20)
    (agrees : Ecdsa.verifyEncoded false key.data signature.data.dropLast
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).val = verdict)
    (more : let sig := input.scriptSig.code.val
            let m := verifierMemory tx.body i input sig hash
            ∀ {z a t : X86.State}, CheckSigCall m sig hash signature key z a →
              CheckSigCode a.mem → FromConstructor m i sig hash a.mem →
              DispatchHandler a t signature → t.regs 0 = parseBit verdict → next a t) :
    XOrdinaryVerdictThrough tx i input hash signature key method verdict next := by
  unfold XOrdinaryVerdictThrough
  apply XSignerThrough.advance path
  rintro j s u t y origin source returned ⟨_, _, _, _, digest⟩
  obtain ⟨fs, held, orig, a, v, out, w, h, b, q, z, r, x, p, caller, mapped, fixed,
    entry, done, choice, back, built, copy, route, ok, call, step, invoke, view⟩ := origin
  have site := invoke.site step route copy built back choice done entry ok view
  have nil := invoke.noCache step route copy built back choice done entry
  obtain ⟨d, reached⟩ := submitOrdinary source returned site nil valid fit unlock size
  obtain ⟨e, early⟩ := reached.route
  obtain ⟨f, crypto⟩ := early.invoke reached
  obtain ⟨access, arguments⟩ := reached.operandsFor early crypto returned.slice invoke step route
    copy built back choice done entry ok unlock
  have args := reached.payloads invoke step route copy built back choice done entry ok view unlock
  have actual : OrdinaryInputs tx i hash signature key method f := by
    obtain ⟨pub, der, msg⟩ := arguments
    rw [reached.call.packet] at pub der msg
    exact ⟨pub.trans args.1, der.trans args.2,
      msg.trans ((reached.call.digestSlice returned.slice).trans digest)⟩
  have checked := (ScriptCrypto.verify_reads actual.1 actual.2.1 actual.2.2).trans agrees
  have measured := crypto.requestFields actual.1 actual.2.1 unlock reached early access
  have before := And.intro
    (reached.call.caller.2.2.2.1.trans (returned.frame.fs.trans fs))
    ((held.trans returned.frame.kept).trans reached.call.kept)
  refine ⟨d, e, f, reached, early, crypto, access, arguments, actual, checked, measured, ?_⟩
  intro scratch
  obtain ⟨resume, proof⟩ := measured.grant scratch
  obtain ⟨handler, finished⟩ := proof.returns crypto early reached invoke
  have restored := finished.handler proof crypto early reached before invoke step call route
    copy built back choice done entry caller
  have bit := finished.value.trans (proof.value.trans (congrArg parseBit checked))
  exact ⟨r, x, resume, handler, orig, a, invoke, proof, finished, bit, caller,
    mapped, fixed, restored, more caller mapped fixed restored bit⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
