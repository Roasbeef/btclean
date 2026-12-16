import BtcLean.Impl.ISA.Spend.KeyHashLegacySignerX86

/-!
  # The ordinary x86-64 signer reaches the original checker

  Checked claims:
  * The signing caller, engine and empty cache reach the actual dispatch.
  * The returned key and digest operands remain tied to their earlier invocation.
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

/-- The selected verifier is resumed after each permitted ordinary
signer response. The returned memory retains the original operands. -/
theorem XSignerThrough.advance {P Q : X86.State → X86.State → Prop}
    (path : XSignerThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u t y : X86.State},
      SignerOrigin tx i input hash signature key method j u →
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SignerReturned u t y → P j y → Q j y) :
    XSignerThrough tx i input hash signature key method verdict Q := by
  unfold XSignerThrough at path ⊢
  apply XDriverThrough.linked path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨j, s, u, v, a, y, origin, site, state, run, ret, returned, rest⟩
  exact ⟨j, s, u, v, a, y, origin, site, state, run, ret, returned,
    more origin site returned rest⟩

/-- The saved receiver and cache survive the measured ordinary
hash return, which reaches the checked dispatcher. -/
theorem submitOrdinary {j s u t y : X86.State}
    (source : LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
      tx.body i hash signature.data method j s u)
    (returned : SignerReturned u t y)
    (site : LegacySite (verifierMemory tx.body i input input.scriptSig.code.val hash) i method j)
    (nil : readLE j.mem (window 0 + 88) 8 = 0)
    (valid : i < tx.body.inputs.val.length) (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : hash.length = 20) :
    ∃ d, DispatchAt j y d := by
  have upper : CheckUpper j.mem y.mem := fun addr n lo hi =>
    (returned.frame.upper addr n lo hi).trans
      (source.upper _ _ (le_trans (by decide) lo) hi)
  have kept := source.kept.trans returned.frame.kept
  obtain ⟨sp, bp, thread, _, low, high⟩ := returned.caller
  obtain ⟨d, call⟩ := DispatchCall.resume returned.pc sp bp thread low high
    (dispatchImages valid fit unlock size kept)
    ((upper _ _ (by decide) (by decide)).trans site.pointer)
    ((upper _ _ (by decide) (by decide)).trans site.engine)
    ((upper _ _ (by decide) (by decide)).trans nil)
  exact ⟨d, call, call.upper upper, dispatchImages valid fit unlock size (kept.trans call.kept),
    call.pushed⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
