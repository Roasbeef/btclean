import BtcLean.Impl.ISA.X86.VerifyNullFindInvoke

/-!
  # The x86 reader distinguishes a live token from exhaustion

  Checked claims:
  * The branch follows the result of reading the suffix.
  * Both cursors, the program objects and all saved registers survive that branch.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader's return and Boolean test preserve the deletion count,
the original script objects and the retained prefix. The new iterator
comes from the Script read of the current suffix. -/
structure NullFindRead (hash : List UInt8) (r : Nat → Word)
    (i n : Nat) (bytes : List UInt8) (ok : Bool) (s : State) : Prop where
  /-- Only true goes to the register reload before the copy. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + (if ok then 433 else 895)
  /-- TLS and the direction flag keep their caller values. -/
  frame : s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- The start of the input fragment stays in RBX. -/
  slots : FindSlots i 0 s
  /-- The program, pattern and mapped code are intact. -/
  inputs : NullFindObjects hash s.mem
  /-- All caller saves and links remain intact. -/
  saved : FindSaved r s.mem
  /-- The actual iterator has advanced by the encoded width. -/
  locals : FindLocals s.mem (lockAt (i + n)) bytes

/-- The checked AL test takes the branch determined by the independent
token result and retains both cursors of the consumed fragment. -/
theorem NullFindReady.readAt
    (ready : NullFindReady hash r i bytes s)
    (size : hash.length = 20) (limit : i ≤ 25) (room : bytes.length ≤ 25)
    (ok : Bool) (read : ∀ p op value,
      Core.ReadResult ((Script.payToPubKeyHashScript hash).drop i) (lockAt i) p op value →
      value = (if ok then 1 else 0) ∧ p = lockAt (i + n)) :
    ∃ t, CheckedTrace permissions s t ∧ FindReads s.mem t.mem ∧
      NullFindRead hash r i n bytes ok t := by
  obtain ⟨u, path, pc, tls, slots, keep, result⟩ := ready.invoke size limit
  obtain ⟨al, curr⟩ := read _ _ _ result
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have input := ready.inputs.afterReads keep.reads size
  obtain ⟨_, t, step, site, fs, mem, regs⟩ :=
    readerTest (f := u.flags) (fs := u.fsBase) (input.source.findCode size) ex ok al
  rw [← pc] at step
  change CheckedTrace permissions u t at step
  have reads : FindReads s.mem t.mem := by rw [mem]; exact keep.reads
  have locals := keep.locals ready.locals room
  rw [curr] at locals
  exact ⟨t, path.trans step, reads, ⟨site,
    ⟨fs.trans (tls.trans ready.frame.1),
      (CheckedTrace.direction (path.trans step)).trans ready.frame.2⟩,
    slots.keep (fun j _ _ _ _ => congrFun regs j), ready.inputs.afterReads reads size,
    reads.saved ready.saved, by rw [mem]; exact locals⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
