import BtcLean.Impl.ISA.RV64.EngineWitnessSigningOutputsCursor

/-!
  # The RV64 output slice after the count

  Checked claims:
  * A nil error selects the measured table and zero cursor.
  * The new count save preserves the signed transaction and live stream.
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

/-- The count writer returns to the measured output loop. Even a
zero count takes the first signed test before any table read. -/
theorem OutputCountSent.start (sent : OutputCountSent baseMem tx i h sig method ptr scratch u v) :
    ∃ t, CheckedTrace permissions v t ∧ OutputCursor baseMem tx i h sig method ptr 0 t := by
  obtain ⟨pc, top, g, ok, _⟩ := sent.returned
  have img := SigningSerial.bodyMethod sent.ready.linked
  have hdr := sent.ctx.saved.2.1
  obtain ⟨t, step, loc, sp, thread, table, len, addr, index, mem⟩ :=
    serializerOutputsStart img.1 img.2.1 (readable (by decide)) (by decide) top
      (separate (by decide) (by decide +kernel) (by decide)) (writable (by decide) (by decide))
      ok (by rw [hdr]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [hdr]; exact ⟨by decide, readable (by decide)⟩)
  rw [← pc] at step
  have actual : readLE v.mem (signingSP + 72 + 40) 8 = word (outputCount tx.body i method) :=
    sent.ctx.data.fields.outputs.1
  rw [hdr, actual] at mem len
  have frame : Framed v.mem t.mem (bodySP + 80) 32 := mem.symm ▸ inputLength_frame _
  have after := sent.ctx.localEdit frame (by
    rw [mem]; exact DisjointRead.read_store (separate (by decide) (by decide) (by decide)) _ _)
  refine ⟨t, step, after, ?_, loc, ⟨sp, thread.trans g⟩, table.trans hdr, ?_, len, ?_, index⟩
  · exact sent.ready.stack frame (by decide) (by decide)
  · rw [addr, hdr, mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact (BitVec.add_zero _).symm
  rw [mem, Scan.read_eight]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
