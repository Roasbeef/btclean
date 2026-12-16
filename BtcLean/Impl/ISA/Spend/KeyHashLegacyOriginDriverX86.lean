import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginMessageX86

/-!
  # The signing frame at the x86-64 driver return

  Checked claims:
  * Both SHA calls and both result transfers retain the same verifier invocation.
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

/-- Each pair of SHA replies retains the selected signing frame
through the return to the original signer. -/
theorem XDriverThrough.linked {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XDriverThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u w g x q z k v f : X86.State} {scratch : Memory}
      {done : BodyReturned tx i hash signature.data method (u.regs 0) q z},
      SignerOrigin tx i input hash signature key method j u →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningGrant scratch k g → DriverReturned f v → SignerFrame u v →
      P (u.regs 0) w g x q z done v → Q (u.regs 0) w g x q z done v) :
    XDriverThrough tx i input hash signature key method verdict Q := by
  unfold XDriverThrough XSecondThrough XSumThrough at path ⊢
  apply XMessageThrough.linked path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ origin site alloc frame
    ⟨s, run, req, fs, push, answer⟩
  refine ⟨s, run, req, fs, push, fun scratch => ?_⟩
  obtain ⟨t, a, grant, call, arg, seg, link, rest⟩ := answer scratch
  refine ⟨t, a, grant, call, arg, seg, link, fun other => ?_⟩
  obtain ⟨v, second, held, code, b, out, trace, ret, state, pattern, output⟩ := rest other
  have now := state.signer second ((grant.signer (frame.push push fs)).push link seg)
  exact ⟨v, second, held, code, b, out, trace, ret, state, pattern,
    more origin site alloc state now output⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
