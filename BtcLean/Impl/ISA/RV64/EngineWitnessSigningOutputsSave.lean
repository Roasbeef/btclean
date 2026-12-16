import BtcLean.Impl.ISA.RV64.EngineWitnessSigningOutputsHeld

/-!
  # The measured RV64 output cursor stores

  Checked claims:
  * Only an active cursor reaches the two saves, keeping the witness flag intact.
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

/-- The checked active branch preserves the full stream and the edited
records while saving the current index and slot for the next iteration. -/
theorem OutputCursor.save (cursor : OutputCursor baseMem tx i h sig method ptr n t)
    (lt : n < outputCount tx.body i method) :
    ∃ v, CheckedTrace cursor.ctx.space.outputs.grant t v ∧
      v.pc = btcdRV64TxEncodeBodyBase + 438 ∧ v.regs = t.regs ∧
      OutputHeld baseMem tx i h sig method ptr n v.mem ∧
      WireWriter v.mem (SerializerOutputs.bytes cursor.ctx.effective n) ∧
      v.regs 6 = readLE v.mem (signingSP + 104) 8 + word (8 * n) := by
  obtain ⟨u, test, loc, regs, mem⟩ := cursor.test lt.le
  rw [ite_eq_left lt] at loc
  have img := SigningSerial.bodyMethod cursor.ready.linked
  obtain ⟨v, step, pc, same, stores⟩ := serializerOutputsSave img.1 img.2.1 (by decide)
    cursor.caller.1 (separate (by decide) (by decide +kernel) (by decide))
    (writable (by decide) (by decide))
  rw [← loc, ← regs, ← mem] at step
  have frame : Framed t.mem v.mem (bodySP + 80) 32 := stores.symm ▸ inputCursors_frame _ _
  have words := inputCursors_read t.mem (t.regs 8) (t.regs 6)
  rw [← stores] at words
  obtain ⟨index, count, flag, next⟩ := words
  have ctx := cursor.ctx.localEdit frame flag
  have addr : t.regs 6 = readLE v.mem (signingSP + 104) 8 + word (8 * n) := by
    rw [frame _ _ (separate (by decide) (by decide) (by decide))]
    exact cursor.slot
  exact ⟨v, test.trans (step.mono (CloneOutput.prior cursor.ctx.space)), pc, same,
    ⟨ctx, by rw [ctx.outputLength.1]; exact lt, index.trans cursor.index, count.trans cursor.saved,
      next.trans addr⟩, cursor.ready.stack frame (by decide) (by decide), by rw [same, addr]⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
