import BtcLean.Impl.ISA.X86.VerifyInitialBranch
import BtcLean.Impl.ISA.X86.VerifyBackupNullSetup

/-!
  # The first backup iteration with a null signature

  The verified first CALL reserves both header slots. Clearing the
  first destination and advancing to the second slot use only checked
  client instructions and leave all earlier storage untouched.

  Checked claims:
  * The first slot has three zero words when the loop reaches +1428.
  * The caller frame and the allocated key remain live throughout this iteration.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)
open Core.SequencePool (payload)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {key sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

/-- The active array and freshly allocated saved array have advanced
one slot each. The first saved vector is empty and owns no bytes. -/
structure NullAdvanced (b u : State) : Prop where
  /-- No further service runs before the key iteration. -/
  path : CheckedTrace permissions b u
  /-- The first iteration selects the next header. -/
  pc : u.pc = coreAMD64VerifyScriptBase + 1428
  /-- The original registers and thread are live. -/
  caller : u.fsBase = 0x6000 ∧ Live sp (registers 9) u.regs
  /-- The destination and source address the key. -/
  slots : u.regs 3 = source true ∧ u.regs 13 = cursor true ∧ u.regs 14 = vector
  /-- The entire first header is null. -/
  item : Output.Header u.mem vector 0 0 0
  /-- Only the first saved slot has changed. -/
  writes : Framed b.mem u.mem vector 24

/-- The array reply leads directly to key processing, even though the
signature header counts toward the source length and the allocation size. -/
theorem firstNull (request : SavedPairRequest t s) (reply : Granted 1302 vector 48 s b)
    (src : Output.Header b.mem (source false) 0 0 0)
    (loaded : Mapped coreAMD64VerifyScriptBase verdictCode b.mem)
    (ex : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size) :
    ∃ u, NullAdvanced b u := by
  have saved := reply.keep.2.2.2.1
  have index := (saved 3 (by decide)).trans request.saved.2.2
  have bp := (saved 5 (by decide)).trans request.saved.1
  have finish := request.bounds.1
  rw [← reply.memory] at finish
  have order : readLE b.mem (sp + 1904#64) 8 ≠ b.regs 3 := by
    rw [finish, index]
    decide
  have phase := copyNull (f := b.flags) (fs := b.fsBase) loaded (readable (by decide)) bp order
    (by rw [index]; exact sourceRead false)
    (by rw [reply.value]; exact cursorWrite false)
    (by rw [index]; exact src.1) (by rw [index]; exact src.2.1) ex
  rw [← reply.pc] at phase
  obtain ⟨_, c, path, pc, tls, top, frame, status, old, dst, vec, len, arg, mem⟩ := phase
  have first : CheckedTrace permissions b c := path
  rw [reply.value] at mem dst vec
  rw [index] at old
  have clear : Framed b.mem c.mem vector 24 := by
    rw [mem]
    unfold StackCopy.cleared
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  have input := VectorFrame.header clear
    (separate (by decide) (by decide) (by decide)) src
  have stage := backupNullSetup (fs := c.fsBase) (f := c.flags) (Eval.preserve first loaded ex)
    len dst arg (by rw [old]; exact sourceRead false) (cursorWrite false)
    (by rw [old]; exact separate (by decide) (by decide) (by decide))
    (by rw [old]; exact input.1) (by rw [old]; exact input.2.1) ex
  rw [← pc] at stage
  obtain ⟨_, v, trace, loc, thread, heap, rsp, rbp, err, addr, dest, start, null, zero⟩ := stage
  have next : CheckedTrace permissions c v := trace
  have keep : Framed b.mem v.mem vector 24 := by
    rw [heap]
    exact fun a k gap => (backupHeader_frame _ _ _ _ a k gap).trans (clear a k gap)
  have header : Output.Header v.mem vector 0 0 0 := by
    rw [heap]
    exact backupHeader_fields ..
  have stop := (keep _ _ (separate (by decide) (by decide) (by decide))).trans finish
  have final := backupAdvance (fs := v.fsBase) (f := v.flags)
    (Eval.preserve (first.trans next) loaded ex)
    (readable (by decide)) (rbp.trans frame) dest
    (Spend.xSlot (cursorWrite false) (by decide))
    (separate (by decide) (by decide) (by decide)) stop ex
  rw [← loc] at final
  obtain ⟨_, u, advance, site, seg, out, stack, base, orig, head, slot, array⟩ := final
  rw [null, zero] at out
  rw [addr, old] at site head
  refine ⟨u, (first.trans next).trans advance, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨head, slot, ?_⟩, ?_, ?_⟩
  · rw [site]
    rfl
  · exact seg.trans (thread.trans (tls.trans (reply.keep.2.2.1.trans request.tls)))
  · exact stack.trans (rsp.trans (top.trans reply.rsp))
  · exact base.trans (rbp.trans frame)
  · exact orig.trans (err.trans (status.trans ((saved 15 (by decide)).trans request.saved.2.1)))
  · exact array.trans (start.trans vec)
  · rw [out]
    exact header.setFinish _
  rw [out]
  exact Framed.write (by decide) keep

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
