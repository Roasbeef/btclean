import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginCopyX86

/-!
  # The x86-64 signer at transaction serialization

  Checked claims:
  * The live closure retains the original signing return, caller and result allocation.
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

/-- Each scratch choice carries the original invocation, actual result
grant and surviving caller into the body serializer. -/
theorem XBodyThrough.linked {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XBodyThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u w g x q k : X86.State} {scratch : Memory},
      SignerOrigin tx i input hash signature key method j u →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningGrant scratch k g → SignerFrame u q →
      P (u.regs 0) w g x q → Q (u.regs 0) w g x q) :
    XBodyThrough tx i input hash signature key method verdict Q := by
  unfold XBodyThrough XScratchThrough XReceiveThrough XPoolThrough XEncoderThrough
    XCallbackThrough XTableThrough XAssertionThrough XResetThrough XHashStateThrough
    XWriterThrough XBufferThrough at path ⊢
  apply XInputSliceThrough.linked path
  rintro _ _ _ _ _ _ _ _ _ origin site cut exit entry start copy _ ready
    ⟨before, d, req, replies⟩
  refine ⟨before, d, req, ?_⟩
  intro scratch
  obtain ⟨g, grant, held, after, x, writer, k, ask, results⟩ := replies scratch
  have frame := writer.signer cut exit entry start copy ready req grant
  refine ⟨g, grant, held, after, x, writer, k, ask, ?_⟩
  intro privateStack
  obtain ⟨y, fresh, state, z, result, reset, ptr, a, request, answers⟩ := results privateStack
  refine ⟨y, fresh, state, z, result, reset, ptr, a, request, ?_⟩
  intro temp
  obtain ⟨e, table, live, c, atCall, f, enc, pool, b, invoke, choices⟩ := answers temp
  refine ⟨e, table, live, c, atCall, f, enc, pool, b, invoke, ?_⟩
  intro first
  obtain ⟨h, m, answer, alloc, grants⟩ := choices first
  refine ⟨h, m, answer, alloc, ?_⟩
  intro second
  obtain ⟨r, buf, saved, q, body, space, prior⟩ := grants second
  have fs : q.fsBase = x.fsBase := by
    rw [body.call.caller.2.2.2.1, saved.caller.2.2.2.1, invoke.call.caller.2.2.2.1,
      enc.call.caller.2.2.2.1, atCall.call.caller.2.2.2.1]
  exact ⟨r, buf, saved, q, body, space,
    more origin site grant (frame.during body.frame (by decide) fs) prior⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
