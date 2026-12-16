import BtcLean.Impl.ISA.RV64.EngineWitnessSigningVersionStack

/-!
  # The measured RV64 version prologue

  Checked claims:
  * The current guard and capacity lead through each spill.
  * All live argument registers survive to the version load.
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

/-- The serializer supplies each input and every stack check needed
to reach the first transaction load with its measured receiver and slice. -/
theorem SerializerBody.saveVersion (state : SerializerBody baseMem tx i h sig method ptr b d) :
    ∃ v, CheckedTrace permissions d v ∧ v.pc = btcdRV64TxEncodeBodyBase + 88 ∧
      v.regs 2 = bodySP ∧ v.regs 27 = 0x6000 ∧ v.regs 10 = signingSP + 72 ∧
      v.regs 11 = writerPtr ∧ v.regs 12 = hashPtr ∧ v.regs 15 = buffer ∧
      v.regs 17 = 8 ∧ v.mem = versionLocals d.mem := by
  have img := SigningSerial.bodyMethod state.linked
  have write : Span permissions.writable bodySP 176 := writable (by decide) (by decide)
  have safe : DisjointRead bodySP 176 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size :=
    separate (by decide) (by decide +kernel) (by decide)
  obtain ⟨top, thread⟩ := state.call.caller
  obtain ⟨u, step, pc, sp, g, tx, table, receiver, proto, mode, data, len, cap, mem⟩ :=
    serializerStartVersion img.1 img.2.1 safe write (by decide)
      (top.trans (by decide)) (by rw [thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread, state.guard, top]; decide)
  rw [← state.call.pc] at step
  obtain ⟨tag, digest⟩ := state.call.writer
  obtain ⟨buf, length, capacity⟩ := state.call.slice
  rw [state.call.link, tag, digest, buf] at mem
  have code := (versionFrame_frame (m := d.mem) (sp := bodySP)
    (btcdRV64TxEncodeBase + 202) writerPtr hashPtr buffer).mapped safe img.1
  rw [← mem] at code
  obtain ⟨v, save, pos, head, gor, hdr, obj, key, src, full, fields⟩ :=
    serializerVersionArgs code img.2.1 safe write (by decide) sp
      (proto.trans state.call.mode.1) (mode.trans state.call.mode.2)
      (len.trans length) (cap.trans capacity)
  rw [← pc] at save
  rw [mem, tx, state.call.tx, table, tag, receiver, digest, data, buf] at fields
  exact ⟨v, step.trans save, pos, head, gor.trans (g.trans thread),
    hdr.trans (tx.trans state.call.tx), obj.trans (table.trans tag),
    key.trans (receiver.trans digest), src.trans (data.trans buf), full, fields⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
