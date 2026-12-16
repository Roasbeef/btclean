import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginWrittenX86

/-!
  # The signing frame at the x86-64 preimage submission

  Checked claims:
  * Both the deferred release and method write retain the original verifier.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8}

open BtcLean.Serialize

/-- Each send, method buffer and final update preserve the signer
at the actual driver continuation. -/
theorem XMessageThrough.linked {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XMessageThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u w g x q z k v : X86.State} {scratch : Memory}
      {done : BodyReturned tx i hash signature.data method (u.regs 0) q z},
      SignerOrigin tx i input hash signature key method j u →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningGrant scratch k g → SignerFrame u v →
      P (u.regs 0) w g x q z done v → Q (u.regs 0) w g x q z done v) :
    XMessageThrough tx i input hash signature key method verdict Q := by
  unfold XMessageThrough XTagWriterThrough XTagMethodThrough XTagBufferThrough
    XTagCallThrough XReleasedThrough XDeferThrough at path ⊢
  apply XBodyWrittenThrough.linked path
  rintro _ _ _ _ _ _ q _ _ _ origin site alloc frame done
    ⟨final, s, k, trace, start, go, req, fs, send⟩
  refine ⟨final, s, k, trace, start, go, req, fs, fun choice => ?_⟩
  obtain ⟨a, b, c, sent, exit, pop, returned, fs1, d, load, tag, fs2,
    e, f, h, j, ask, size, test, resume, measured, call, request, fs3, grants⟩ := send choice
  refine ⟨a, b, c, sent, exit, pop, returned, fs1, d, load, tag, fs2,
    e, f, h, j, ask, size, test, resume, measured, call, request, fs3, fun scratch => ?_⟩
  obtain ⟨l, buf, ready, fs4, m, run, atCall, fs5, n, o, p, t, put, ret, out, step,
    writer, fs6, actual, replies⟩ := grants scratch
  refine ⟨l, buf, ready, fs4, m, run, atCall, fs5, n, o, p, t, put, ret, out, step,
    writer, fs6, actual, fun temp => ?_⟩
  obtain ⟨y, r, v, reply, back, leave, state, fs7, rest⟩ := replies temp
  have seg : v.fsBase = q.fsBase := by
    rw [fs7, fs6, fs5, fs4, fs3, fs2, fs1, fs, done.caller.2.2.2.1]
  exact ⟨y, r, v, reply, back, leave, state, fs7,
    more origin site alloc (frame.during state.data.history (by decide) seg) rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
