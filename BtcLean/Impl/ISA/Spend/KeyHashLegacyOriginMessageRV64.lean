import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginWrittenRV64

/-!
  # The RV64 message continuation during ordinary signing

  Checked claims:
  * The same original invocation witnesses the full signed message after the final method word
    has been appended.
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

/-- The same original invocation witnesses the full signed message
after the final method word has been appended. -/
theorem RVMessageThrough.linked
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVMessageThrough tx i input hash signature key method verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {j u w b x d v : State},
      RVSignerOrigin tx i input hash signature key method verdict j u →
      Core.Heap.Preserved live old 296 u.mem x.mem → SigningUpper u.mem x.mem →
      P (u.regs 10) w b x d v → Q (u.regs 10) w b x d v) :
    RVMessageThrough tx i input hash signature key method verdict Q := by
  unfold RVMessageThrough RVTagWriterThrough RVTagMethodThrough RVTagBufferThrough
    RVTagCallThrough RVReleasedThrough RVDeferThrough at path ⊢
  apply RVBodyWrittenThrough.linked path unlock
  rintro j u w b x d _ origin held upper ⟨s, path, h, req, answers⟩
  refine ⟨s, path, h, req, fun first => ?_⟩
  obtain ⟨a, e, sent, returned, h1, done, f, run, h2, tag, k, size, reg, h3, call, grants⟩ :=
    answers first
  refine ⟨a, e, sent, returned, h1, done, f, run, h2, tag, k, size, reg, h3, call,
    fun second => ?_⟩
  obtain ⟨t, grant, ready, q, check, h4, method, r, put, h5, write, h6, request, last⟩ :=
    grants second
  refine ⟨t, grant, ready, q, check, h4, method, r, put, h5, write, h6, request,
    fun third => ?_⟩
  obtain ⟨y, v, reply, back, state, rest⟩ := last third
  exact ⟨y, v, reply, back, state, more origin held upper rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
