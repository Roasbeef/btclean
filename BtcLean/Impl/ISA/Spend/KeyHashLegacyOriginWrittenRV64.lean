import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginBodyRV64

/-!
  # The RV64 written continuation during ordinary signing

  Checked claims:
  * The version, both counted vectors and lock time are written for the same selected verifier
    under every serializer response.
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

/-- The version, both counted vectors and lock time are written for
the same selected verifier under every serializer response. -/
theorem RVBodyWrittenThrough.linked
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVBodyWrittenThrough tx i input hash signature key method verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {j u w b x d v : State},
      RVSignerOrigin tx i input hash signature key method verdict j u →
      Core.Heap.Preserved live old 296 u.mem x.mem → SigningUpper u.mem x.mem →
      P (u.regs 10) w b x d v → Q (u.regs 10) w b x d v) :
    RVBodyWrittenThrough tx i input hash signature key method verdict Q := by
  unfold RVBodyWrittenThrough RVOutputsWrittenThrough RVOutputWriterThrough
    RVOutputCountThrough RVInputsWrittenThrough RVCountWrittenThrough RVInputCountThrough
    RVVersionWrittenThrough RVVersionThrough at path ⊢
  apply RVBodyThrough.linked path unlock
  rintro j u w b x d origin held upper ⟨t, start, ask, replies⟩
  refine ⟨t, start, ask, fun first => ?_⟩
  obtain ⟨a, grant, version, k, call, body, stream, counts⟩ := replies first
  refine ⟨a, grant, version, k, call, body, stream, fun second => ?_⟩
  obtain ⟨q, written, state, saved, s, run, cursor, inputs⟩ := counts second
  refine ⟨q, written, state, saved, s, run, cursor, fun rows => ?_⟩
  obtain ⟨e, walk, complete, sizes⟩ := inputs rows
  refine ⟨e, walk, complete, fun third => ?_⟩
  obtain ⟨f, sent, g, test, head, outputs⟩ := sizes third
  refine ⟨f, sent, g, test, head, fun records => ?_⟩
  obtain ⟨h, path, full, finish⟩ := outputs records
  refine ⟨h, path, full, fun fourth => ?_⟩
  obtain ⟨v, lock, returned, rest⟩ := finish fourth
  exact ⟨v, lock, returned, more origin held upper rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
