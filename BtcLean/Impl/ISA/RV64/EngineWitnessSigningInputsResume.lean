import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsRead

/-!
  # The two RV64 loop increments after a nil input return

  Checked claims:
  * The reloaded header and length match the same selected transaction.
  * The next pointer and cursor advance by eight bytes and one record.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior : List UInt8} {n : Nat}

/-- Given a completed input and its actual nil return, the checked back
edge restores the next active cursor without changing the SHA state. -/
theorem InputHeld.resume (held : InputHeld baseMem tx i h sig method ptr n t.mem)
    (ready : WireWriter t.mem (SerializerInputs.bytes held.ctx.effective (n + 1)))
    (pc : t.pc = btcdRV64TxEncodeBodyBase + 350)
    (caller : t.regs 2 = bodySP ∧ t.regs 27 = 0x6000) (ok : t.regs 10 = 0) :
    ∃ v, CheckedTrace permissions t v ∧ InputCursor baseMem tx i h sig method ptr (n + 1) v := by
  have img := SigningSerial.bodyMethod ready.linked
  obtain ⟨v, step, loc, top, g, txp, count, slot, index, mem⟩ :=
    serializerInputsBack img.1 img.2.1 (readable (by decide)) (by decide) caller.1 ok
  rw [← pc] at step
  have ctx : WireBody baseMem tx i h sig method ptr v.mem := mem.symm ▸ held.ctx
  refine ⟨v, step, ctx, ?_, loc, ⟨top, g.trans caller.2⟩, txp.trans held.ctx.saved.2.1,
    ?_, count.trans held.count, ?_, ?_⟩
  · change WireWriter v.mem (SerializerInputs.bytes held.ctx.effective (n + 1))
    rw [mem]
    exact ready
  · rw [mem, slot, held.address, BitVec.add_assoc, Nat.mul_succ]
    unfold word
    rw [BitVec.ofNat_add]
    rfl
  · rw [mem, held.count]
  rw [index, held.index]
  unfold word
  rw [BitVec.ofNat_add]
  rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
