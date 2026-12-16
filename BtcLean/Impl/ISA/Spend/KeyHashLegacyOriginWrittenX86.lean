import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginBodyX86

/-!
  # The caller of both x86-64 serialization loops

  Checked claims:
  * All measured input and output writes retain the signer at body entry.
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

/-- Both loops and their independently chosen update stacks use
the body entry reached from the retained signer. -/
theorem XBodyWrittenThrough.linked {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XBodyWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u w g x q k f : X86.State} {scratch : Memory},
      SignerOrigin tx i input hash signature key method j u →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningGrant scratch k g → SignerFrame u q →
      BodyReturned tx i hash signature.data method (u.regs 0) q f →
      P (u.regs 0) w g x q f → Q (u.regs 0) w g x q f) :
    XBodyWrittenThrough tx i input hash signature key method verdict Q := by
  unfold XBodyWrittenThrough XOutputsWrittenThrough XOutputWriterThrough
    XOutputCountThrough XInputsWrittenThrough XCountWrittenThrough XInputCountThrough
    XWrittenThrough XVersionThrough at path ⊢
  apply XBodyThrough.linked path
  rintro _ _ _ _ _ _ _ _ _ origin site alloc frame ⟨e, state, req, replies⟩
  refine ⟨e, state, req, ?_⟩
  intro tmp
  obtain ⟨t, reply, written, d, call, children⟩ := replies tmp
  refine ⟨t, reply, written, d, call, ?_⟩
  intro scratch
  obtain ⟨v, sent, ctx, ready, a, start, cur, inputs⟩ := children scratch
  refine ⟨v, sent, ctx, ready, a, start, cur, ?_⟩
  intro inputChoices
  obtain ⟨b, rows, full, count⟩ := inputs inputChoices
  refine ⟨b, rows, full, ?_⟩
  intro countChoice
  obtain ⟨c, update, y, first, cursor, outputs⟩ := count countChoice
  refine ⟨c, update, y, first, cursor, ?_⟩
  intro outputChoices
  obtain ⟨s, records, done, rest⟩ := outputs outputChoices
  refine ⟨s, records, done, ?_⟩
  intro lockChoice
  obtain ⟨z, last, returned, tail⟩ := rest lockChoice
  exact ⟨z, last, returned, more origin site alloc frame returned tail⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
