import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWirePoint

/-!
  # Calling the RV64 outpoint writer from a measured record

  Checked claims:
  * A guarded input writer saves its caller frame.
  * Its loaded row and the original writer reach the outpoint helper.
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

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The input writer sets up its frame, dereferences the current
grant and calls the outpoint writer at the start of that same row. -/
theorem InputInvocation.enter (inv : InputInvocation baseMem tx i h sig method ptr n t) :
    ∃ u, CheckedTrace inv.held.ctx.space.outputs.grant t u ∧
      PointInvocation baseMem tx i h sig method ptr n u := by
  have img := SigningSerial.inputMethod inv.ready.linked
  have caller : t.regs 2 = wireInputSP + 80 := inv.caller.1
  have safe : DisjointRead wireInputSP 144 btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size :=
    separate (by decide) (by decide +kernel) (by decide)
  obtain ⟨v, step, pc, sp, g, tab, obj, proto, ver, row, buf, len, cap, mem⟩ :=
    inputStart img.1 img.2.1 safe (writable (by decide) (by decide)) (by decide) caller
      (by rw [inv.caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [inv.caller.2, inv.ready.guard, caller]; decide)
  rw [← inv.pc] at step
  have frame : Framed t.mem v.mem wireInputSP 144 := mem.symm ▸ inputSaved_frame _
  have held := inv.held.stack frame (by decide) (by decide) (by rw [mem]; exact inv.saved.2)
  have ready := inv.ready.stack frame (by decide) (by decide)
  have dst := SigningSerial.inputMethod ready.linked
  obtain ⟨u, run, loc, link, top, thread, table, digest, protocol, version,
    address, data, count, capacity, same⟩ :=
    inputOutpoint (p := inv.held.ctx.space.outputs.grant) (r := v.regs) dst.1 dst.2.1
      (by rw [row, inv.record]; exact inv.held.firstByte)
  rw [← pc] at run
  have reach := (step.mono (CloneOutput.prior inv.held.ctx.space)).trans run
  refine ⟨u, reach, same.symm ▸ held, ?_, ?_, loc, link,
    ⟨top.trans sp, thread.trans (g.trans inv.caller.2)⟩,
    ⟨table.trans (tab.trans inv.writer.1), digest.trans (obj.trans inv.writer.2)⟩,
    ⟨protocol.trans (proto.trans inv.versions.1), version.trans (ver.trans inv.versions.2)⟩,
    address.trans (row.trans inv.record), data.trans (buf.trans inv.slice.1),
    count.trans (len.trans inv.slice.2.1), capacity.trans (cap.trans inv.slice.2.2)⟩
  · change WireWriter u.mem (SerializerInputs.bytes inv.held.ctx.effective n)
    exact same.symm ▸ ready
  rw [address, row, same, mem]
  exact inv.saved.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
