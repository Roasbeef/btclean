import BtcLean.Impl.ISA.X86.VerifyUnlockFindInvoke

/-!
  # Branching on the reader Boolean

  The proof uses the previously proved result of the linked null
  reader. A fact about the independent read fixes the new cursor
  and the Boolean. No result from the machine is assumed.

  Checked claims:
  * Both branches preserve the original start register and caller.
  * The retained output stays live through the actual AL test.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

open BtcLean.Impl.ISA.TokenizerImages

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader's return and Boolean test preserve the deletion count,
the original script objects and the retained prefix. The new iterator
comes from the Script read of the current suffix. -/
structure FindRead (hash signature : List UInt8) (buffer : Word) (r : Nat → Word)
    (i n : Nat) (bytes : List UInt8) (deleted : Nat) (ok : Bool) (s : State) : Prop where
  /-- Only true goes to the register reload before the copy. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + (if ok then 433 else 895)
  /-- TLS and the direction flag keep their caller values. -/
  frame : s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- The start of the input fragment stays in RBX. -/
  slots : FindSlots i deleted s
  /-- The program, pattern and mapped code are intact. -/
  inputs : FindObjects hash signature buffer s.mem
  /-- All caller saves and links remain intact. -/
  saved : FindSaved r s.mem
  /-- The actual iterator has advanced by the encoded width. -/
  locals : FindLocals s.mem (lockAt (i + n)) bytes

/-- The checked AL test takes the branch determined by the independent
token result and retains both cursors of the consumed fragment. -/
theorem FindReady.readAt
    (ready : FindReady hash signature buffer r i bytes deleted s)
    (size : hash.length = 20) (limit : i ≤ 25) (room : bytes.length ≤ 25)
    (ok : Bool) (read : ∀ p op value,
      Core.ReadResult ((Script.payToPubKeyHashScript hash).drop i) (lockAt i) p op value →
      value = (if ok then 1 else 0) ∧ p = lockAt (i + n)) :
    ∃ t, CheckedTrace permissions s t ∧ FindReads s.mem t.mem ∧
      FindRead hash signature buffer r i n bytes deleted ok t := by
  obtain ⟨u, path, pc, tls, slots, keep, result⟩ := ready.invoke size limit
  obtain ⟨al, curr⟩ := read _ _ _ result
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have input := keep.reads.inputs ready.inputs size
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
    slots.keep (fun j _ _ _ _ => congrFun regs j), reads.inputs ready.inputs size,
    reads.saved ready.saved, by rw [mem]; exact locals⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
