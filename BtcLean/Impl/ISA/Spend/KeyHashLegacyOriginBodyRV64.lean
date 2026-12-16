import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginWriterRV64

/-!
  # The RV64 body continuation during ordinary signing

  Checked claims:
  * Each driver and encoder allocation keeps the same verifier witness when the transaction
    serializer starts.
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

/-- Each driver and encoder allocation keeps the same verifier witness
when the transaction serializer starts. -/
theorem RVBodyThrough.linked
    {P Q : Word → State → State → State → State → Prop}
    (path : RVBodyThrough tx i input hash signature key method verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {j u w b x d : State},
      RVSignerOrigin tx i input hash signature key method verdict j u →
      Core.Heap.Preserved live old 296 u.mem x.mem → SigningUpper u.mem x.mem →
      P (u.regs 10) w b x d → Q (u.regs 10) w b x d) :
    RVBodyThrough tx i input hash signature key method verdict Q := by
  unfold RVBodyThrough RVScratchThrough RVReceiveThrough RVPoolThrough RVEncoderThrough
    RVCallbackThrough RVTableThrough RVResetThrough RVHashStateThrough at path ⊢
  apply RVWriterThrough.linked path unlock
  rintro j u w b x origin held upper ⟨k, request, replies⟩
  refine ⟨k, request, fun first => ?_⟩
  obtain ⟨y, fresh, state, z, reset, initialized, slot, a, call, asked, results⟩ := replies first
  refine ⟨y, fresh, state, z, reset, initialized, slot, a, call, asked, fun second => ?_⟩
  obtain ⟨e, grant, enter, f, callback, g, enc, pool, q, req, reach⟩ := results second
  refine ⟨e, grant, enter, f, callback, g, enc, pool, q, req, fun third => ?_⟩
  obtain ⟨h, p, answer, alloc, later⟩ := reach third
  refine ⟨h, p, answer, alloc, fun fourth => ?_⟩
  obtain ⟨r, buffer, saved, d, body, rest⟩ := later fourth
  exact ⟨r, buffer, saved, d, body, more origin held upper rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
