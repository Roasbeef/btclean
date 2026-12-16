import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodySlots

/-!
  # The allocation continuation and the release capture

  Checked claims:
  * The accepted bound and both headers use the allocation
    result. The second global load retains the original handle.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer channel)

/-- The measured allocation return reaches the checked body reloads,
with the armed defer and the remaining slice arguments in registers. -/
theorem ScratchAt.prepare (ready : ScratchAt method k b) :
    ∃ z, CheckedTrace permissions b z ∧ z.pc = btcdAMD64TxEncodeBase + 264 ∧
      z.regs 4 = serializerSP ∧ z.regs 5 = b.regs 5 ∧ z.regs 14 = b.regs 14 ∧
      z.fsBase = b.fsBase ∧ z.regs 46 = b.regs 46 ∧ z.regs 47 = b.regs 47 ∧
      z.regs 2 = buffer ∧ z.regs 11 = 8 ∧ z.mem = serializerActive b.mem := by
  have img := SigningSerial.encoder ready.linked
  have write : UserSpan permissions.writable serializerSP 160 := writable (by decide) (by decide)
  have small : UserSpan permissions.writable serializerSP 152 := writable (by decide) (by decide)
  have safe := missesText small img.2.1
  obtain ⟨_, d, step, site, regs, same, seg⟩ :=
    serializerBound (r := b.regs) (f := b.flags) (fs := b.fsBase) img.1 img.2.1
  rw [← ready.pc] at step
  have mapped := img.1
  rw [← same] at mapped
  obtain ⟨_, e, save, pos, equal, fs, fields⟩ :=
    serializerSlice (r := d.regs) (f := d.flags) (fs := d.fsBase) mapped img.2.1
      write (by rw [regs]; exact ready.caller.1) (by rw [regs]; rfl)
  rw [← site] at save
  have ptr : d.regs 2 = buffer := by rw [regs]; exact ready.ptr
  rw [ptr, same] at fields
  have header := (serializerHeader_frame b.mem).mapped safe img.1
  rw [← fields] at header
  obtain ⟨_, a, capture, arm, frame, after, copied⟩ :=
    serializerDefer (r := e.regs) (f := e.flags) (fs := e.fsBase) header img.2.1 write
      (readable (by decide)) (by rw [equal, regs]; exact ready.caller.1)
      (by rw [equal, regs]; rfl)
  rw [← pos] at capture
  rw [equal, ptr, fields,
    serializerHeader_frame _ _ _ (separate (by decide) (by decide) (by decide)),
    ready.images.channel] at copied
  change a.mem = serializerCapture b.mem at copied
  have current := (serializerCapture_frame b.mem).mapped safe img.1
  rw [← copied] at current
  obtain ⟨_, z, set, pc, last, done, out⟩ :=
    serializerArm (r := a.regs) (f := a.flags) (fs := a.fsBase) current img.2.1 write
      (by rw [after, equal, regs]; exact ready.caller.1)
  rw [← arm] at set
  rw [copied] at out
  refine ⟨z, ((step.trans save).trans capture).trans set, pc, ?_⟩
  rw [last, after, equal, regs]
  exact ⟨ready.caller.1, rfl, rfl, done.trans (frame.trans (fs.trans seg)), rfl, rfl,
    ready.ptr, rfl, out⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
