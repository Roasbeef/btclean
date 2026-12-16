import BtcLean.Impl.ISA.X86.ExecuteWireLockReturn
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputWalk

/-!
  # The x86-64 lock time from the retained body

  Checked claims:
  * The stored flag skips the witness loop after the output exit.
  * Reading the retained header gives the exact four bytes sent next.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The measured scratch store is disjoint from the body and its saved words. -/
theorem WireBody.buffered (ctx : WireBody tx i hash sig method ptr q m)
    (frame : Framed m heap buffer 8) : WireBody tx i hash sig method ptr q heap :=
  ctx.after (WireFrame.buffered frame (bodySP + 79).toNat) (by decide)
    (frame _ _ (separate (by decide) (by decide) (by decide)))

/-- The transaction in DX carries the original lock time at offset 56.
After the no-witness test those bytes replace the scratch prefix. -/
theorem OutputsComplete.loadLock (done : OutputsComplete tx i hash sig method ptr q s) :
    ∃ t, CheckedTrace done.ctx.space.outputs.grant s t ∧
      WireBody tx i hash sig method ptr q t.mem ∧
      WireWriter t.mem (SerializerOutputs.bytes done.ctx.effective
        done.ctx.effective.outputs.val.length) ∧
      t.pc = btcdAMD64TxEncodeBodyBase + 736 ∧ t.regs 4 = bodySP ∧
      t.regs 14 = 0x6000 ∧ t.fsBase = q.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 3 = buffer ∧ ShaReply.argument t.mem buffer 4 = Codec.encode tx.body.lockTime := by
  have img := SigningSerial.bodyEncoder done.ready.linked
  have prev := CloneOutput.prior done.ctx.space
  obtain ⟨top, _, gor, seg, low, high⟩ := done.caller
  obtain ⟨_, _, _, _, _, _, _, buf, _, _⟩ := done.ctx.saved
  obtain ⟨_, t, trace, pc, sp, _, g, fs, lo, hi, dst, mem⟩ :=
    wireLockBytes (p := done.ctx.space.outputs.grant) (f := s.flags) (fs := s.fsBase)
      (value := tx.body.lockTime) img.1 img.2.1 (cloneRead prev (by decide))
      (by rw [done.source]; exact cloneRead prev (by decide))
      (versionWritable.mono (fun a h => ⟨h.1, prev.2.2 a h.2⟩))
      top done.ctx.flag buf
      (by rw [done.source]; exact (done.ctx.frame.serializerHeader done.ctx.data.header).lock)
  rw [← done.pc] at trace
  have frame : Framed s.mem t.mem buffer 8 := mem.symm ▸ wireWord_frame _ tx.body.lockTime
  refine ⟨t, trace, done.ctx.buffered frame, done.ready.fill frame, pc, sp, g.trans gor,
    fs.trans seg, lo.trans low, hi.trans high, dst, ?_⟩
  rw [mem]
  exact wireWord_bytes _ _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
