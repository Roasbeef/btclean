import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginMessageRV64

/-!
  # The RV64 signer continuation during ordinary signing

  Checked claims:
  * The two final SHA responses and the actual checked signer return retain the original verifier
    and its saved caller.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine

variable {method : UInt8} {verdict : Bool}

/-- The two final SHA responses and the actual checked signer return
retain the original verifier and its saved caller. -/
theorem RVSignerThrough.linked
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVSignerThrough tx i input hash signature key method verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {j u w b x d z c : State},
      RVSignerOrigin tx i input hash signature key method verdict j u →
      Core.Heap.Preserved live old 296 u.mem x.mem → SigningUpper u.mem x.mem →
      SignerReturned x.mem z c →
      P (u.regs 10) w b x d c → Q (u.regs 10) w b x d c) :
    RVSignerThrough tx i input hash signature key method verdict Q := by
  unfold RVSignerThrough RVDriverThrough RVSecondThrough RVSumThrough at path ⊢
  apply RVMessageThrough.linked path unlock
  rintro j u w b x d _ origin held upper ⟨s, run, ask, mem, replies⟩
  refine ⟨s, run, ask, mem, fun first => ?_⟩
  obtain ⟨t, q, grant, path, req, same, later⟩ := replies first
  refine ⟨t, q, grant, path, req, same, fun second => ?_⟩
  obtain ⟨v, hash, keep, z, state, c, returned, rest⟩ := later second
  exact ⟨v, hash, keep, z, state, c, returned, more origin held upper returned rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
