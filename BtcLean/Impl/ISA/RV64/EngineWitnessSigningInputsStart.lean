import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsCursor

/-!
  # Entering the RV64 input loop after CompactSize

  Checked claims:
  * The saved count equals the number of effective signing inputs.
  * The empty input prefix is the version followed by that full count.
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

/-- Every CompactSize reply starts the base loop with the original
table address and the version and count already in the receiver. -/
theorem CompactUpdate.startInputs
    (run : CompactUpdate scratch prior inputCountSP (btcdRV64TxEncodeBodyBase + 258)
      (inputCount tx.body method) s v)
    (ctx : WireBody baseMem tx i h sig method ptr v.mem)
    (ready : WireWriter v.mem (countStream tx.body method)) :
    ∃ t, CheckedTrace permissions v t ∧ InputCursor baseMem tx i h sig method ptr 0 t := by
  obtain ⟨pc, top, g, ok, _⟩ := run.returned
  have img := SigningSerial.bodyMethod ready.linked
  have hdr := ctx.saved.2.1
  obtain ⟨t, step, loc, sp, thread, table, len, addr, index, mem⟩ :=
    serializerInputsStart img.1 img.2.1 (readable (by decide)) (by decide)
      (show v.regs 2 = bodySP from top)
      (separate (by decide) (by decide +kernel) (by decide)) (writable (by decide) (by decide))
      ok (by rw [hdr]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [hdr]; exact ⟨by decide, readable (by decide)⟩)
  rw [← pc] at step
  rw [hdr, ctx.data.count] at mem len
  have frame : Framed v.mem t.mem (bodySP + 80) 32 := mem.symm ▸ inputLength_frame _
  have after := ctx.localEdit frame (by
    rw [mem]; exact DisjointRead.read_store (separate (by decide) (by decide) (by decide)) _ _)
  refine ⟨t, step, after, ?_, loc, ⟨sp, thread.trans g⟩, table.trans hdr, ?_, len, ?_, index⟩
  · rw [SerializerInputs.start, after.length]
    exact ready.stack frame (by decide) (by decide)
  · rw [addr, hdr, mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact (BitVec.add_zero _).symm
  rw [mem, Scan.read_eight]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
