import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginRV64

/-!
  # The RV64 copy continuation during ordinary signing

  Checked claims:
  * The two copy loops retain the actual entry and the selected signing method under all four
    allocator responses.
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

/-- The two copy loops retain the actual entry and the selected signing
method under all four allocator responses. -/
theorem RVOutputThrough.linked
    {P Q : Word → State → State → Prop}
    (path : RVOutputThrough tx i input hash signature key method verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {j u v t c y : State},
      RVSignerOrigin tx i input hash signature key method verdict j u →
      SigningCut u v 116 →
      StripReturned (u.regs 10) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t c →
      P (u.regs 10) c y → Q (u.regs 10) c y) :
    RVOutputThrough tx i input hash signature key method verdict Q := by
  unfold RVOutputThrough RVInputThrough RVCloneThrough at path ⊢
  apply RVHashThrough.linked path unlock
  rintro j actual u origin ⟨eq, v, a, s, t, c, f, cut, call, run, frame, walk, exit,
    read, entry, ask, info, space, choices⟩
  subst actual
  refine ⟨rfl, v, a, s, t, c, f, cut, call, run, frame, walk, exit,
    read, entry, ask, info, space, ?_⟩
  intro first second third fourth
  obtain ⟨b, g, h, k, x, y, z, w, d, e, launch, cursor, init, trace, full, out,
    held, fields, fieldsAt, access, q, r, fin, start, row, loop, done, step, pc, regs, mem,
    rest⟩ := choices first second third fourth
  exact ⟨b, g, h, k, x, y, z, w, d, e, launch, cursor, init, trace, full, out,
    held, fields, fieldsAt, access, q, r, fin, start, row, loop, done, step, pc, regs, mem,
    more origin cut exit entry rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
