import BtcLean.Impl.ISA.X86.EngineWitnessSigningVersionStack

/-!
  # The body supplies the version writer

  Checked claims:
  * The measured mode, table and slice spill into the same
    frame before the transaction version load.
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
open BtcLean.Impl.Btcd.RiscV (readLE_store32)

variable {q r : State}


/-- The registers change only at the opening BP save and stack adjustment. -/
def versionRegs (regs : Nat → Word) : Nat → Word :=
  put (put (put regs 4 (bodySP + 112)) 5 (bodySP + 112)) 4 bodySP

/-- The published body state satisfies the guard, capacity test and
all spill obligations through the actual version load site. -/
theorem SerializerAt.saveVersion (state : SerializerAt tx i hash sig method ptr x r q) :
    ∃ z, CheckedTrace permissions q z ∧ z.pc = btcdAMD64TxEncodeBodyBase + 114 ∧
      z.regs = versionRegs q.regs ∧ z.fsBase = q.fsBase ∧ z.mem = versionLocals q.mem := by
  have img := SigningSerial.bodyEncoder state.linked
  have write : UserSpan permissions.writable bodySP 184 := writable (by decide) (by decide)
  have safe := missesText write img.2.1
  obtain ⟨top, base, thread, _⟩ := state.call.caller
  have guard : UserSpan permissions.readable (q.regs 14 + 16) 8 := by
    rw [thread]
    exact readable (by decide)
  have room : (readLE q.mem (q.regs 14 + 16) 8).toNat < (bodySP + 120).toNat := by
    rw [thread, state.guard]
    decide
  obtain ⟨_, a, step, site, regs, fs, mem⟩ := serializerStartVersion
    (f := q.flags) (fs := q.fsBase) img.1 img.2.1 write guard room top
  rw [← state.call.pc] at step
  rw [base, state.call.writer.1, state.call.writer.2, state.call.slice.1] at mem
  change a.mem = versionStart q.mem at mem
  have code := (versionStart_frame _).mapped safe img.1
  rw [← mem] at code
  obtain ⟨_, b, save, pos, eq, seg, out⟩ := serializerVersionArgs
    (r := a.regs) (f := a.flags) (fs := a.fsBase) code img.2.1 write
    (by rw [regs]; rfl) (by rw [regs]; exact state.call.mode.1)
    (by rw [regs]; exact state.call.mode.2) (by rw [regs]; exact state.call.slice.2.2)
  rw [← site] at save
  rw [mem, show a.regs 0 = signingSP + 72 by rw [regs]; exact state.call.tx] at out
  change b.mem = versionSaved q.mem at out
  have mapped := (versionSaved_frame _).mapped safe img.1
  rw [← out] at mapped
  obtain ⟨_, z, last, pc, same, lastFS, endMem⟩ := serializerVersionSlice
    (r := b.regs) (f := b.flags) (fs := b.fsBase) mapped img.2.1 write
    (by rw [eq, regs]; rfl) (by rw [eq, regs]; exact state.call.slice.2.1)
    (by rw [eq, regs]; exact state.call.slice.2.2)
  rw [← pos] at last
  rw [out, show b.regs 3 = writerPtr by rw [eq, regs]; exact state.call.writer.1,
    show b.regs 1 = hashPtr by rw [eq, regs]; exact state.call.writer.2,
    show b.regs 8 = buffer by rw [eq, regs]; exact state.call.slice.1] at endMem
  exact ⟨z, (step.trans save).trans last, pc, same.trans (eq.trans regs),
    lastFS.trans (seg.trans fs), endMem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
