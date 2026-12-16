import BtcLean.Impl.ISA.X86.VerifyUnlockFindCompare

/-!
  # Reader inputs after the linked pattern test

  A miss keeps the cursor. A match consumes the whole 21-byte
  direct push and performs a second length check. Neither outcome
  modifies the bytes retained so far.

  Checked claims:
  * Both outcomes reach the same reader setup with the input objects.
  * Only a full match updates the cursor and count.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader receives exactly the unconsumed suffix and both
original script objects at the common branch target. -/
structure FindReady (hash signature : List UInt8) (buffer : Word) (r : Nat → Word)
    (i : Nat) (bytes : List UInt8) (deleted : Nat) (s : State) : Prop where
  /-- The next instruction prepares the token read. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + 377
  /-- The guard base and direction flag persist. -/
  frame : s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- Both length registers, cursor and count reflect the decision. -/
  slots : FindSlots i deleted s
  /-- The program, pattern and mapped code are unchanged. -/
  inputs : FindObjects hash signature buffer s.mem
  /-- The caller state and return link remain available. -/
  saved : FindSaved r s.mem
  /-- The spill and inline result agree with the actual cursor. -/
  locals : FindLocals s.mem (lockAt i) bytes

/-- Reaching the reader through the same checked prefix preserves the
outer frame and both scripts for either result of the comparison. -/
theorem FindTest.ready
    (test : FindTest hash signature buffer r cursor bytes deleted s)
    (size : hash.length = 20) (path : CheckedTrace permissions s t)
    (site : t.pc = coreAMD64FindAndDeleteBase + 377)
    (tls : t.fsBase = s.fsBase) (reads : FindReads s.mem t.mem)
    (slots : FindSlots i n t) (locals : FindLocals t.mem (lockAt i) bytes) :
    FindReady hash signature buffer r i bytes n t :=
  ⟨site, ⟨tls.trans test.frame.2.1, path.direction.trans test.frame.2.2⟩, slots,
    reads.inputs test.inputs size, reads.saved test.saved, locals⟩

/-- For an equal 20-byte signature, the physical saved size and
remaining cursor take the checked count update and retry once. -/
theorem FindSlots.consume (slots : FindSlots 2 0 s)
    (site : s.pc = coreAMD64FindAndDeleteBase + 528)
    (input : FindObjects hash signature buffer s.mem) (size : hash.length = 20)
    (count : readLE s.mem findSP 8 = 21) (tag : s.regs 6 = 21)
    (len : s.regs 7 = 21) :
    ∃ t, CheckedTrace permissions s t ∧
      t.pc = coreAMD64FindAndDeleteBase + 377 ∧ t.fsBase = s.fsBase ∧
      t.mem = storeLE 8 s.mem (findSP + 72) (lockAt 23) ∧ FindSlots 23 1 t := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, t, path, pc, tls, mem, stack, atByte, rem, signed, gone, pat, stop⟩ :=
    Eval.Deletion.consume (fs := s.fsBase) (f := s.flags) (input.source.findCode size)
      ex (by rw [slots.stack]; exact readable (by decide))
      (by rw [slots.stack]; exact writable (by decide) (by decide))
      (by rw [slots.stack]; exact count) slots.cursor (by rw [slots.stop]; decide)
      slots.removed tag len
  rw [← site] at path
  rw [slots.stack] at mem
  exact ⟨t, path, pc, tls, mem, ⟨stack.trans slots.stack, atByte, rem, signed, gone,
    pat.trans slots.pattern, stop.trans slots.stop⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
