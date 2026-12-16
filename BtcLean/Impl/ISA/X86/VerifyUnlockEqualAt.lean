import BtcLean.Impl.ISA.X86.VerifyUnlockEqualReady
import BtcLean.Impl.ISA.X86.EvalEqualDispatch

/-!
  # The live x86-64 operands at OP_EQUALVERIFY

  The post-read interpreter increments the charge once. A signed
  offset from the original dispatch table selects the comparison.

  Checked claims:
  * The script source supplies the original table in the live heap.
  * The charged handler starts at +3342 with opcode 136 in RSI,
    an empty reader, four items and OP_CHECKSIG remaining.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original dispatch table remains readable at the comparison
entry, including the signed word at byte offset 228. -/
theorem Source.equalTable (source : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m ∧
    UserSpan permissions.readable (coreAMD64EvalDispatchBase + 228) 4 := by
  obtain ⟨sig, _, _, _, _, _, s, lock, keep⟩ := source
  have table := Dup.tableFor (sig := sig) ((Spend.keyHashLength size).le.trans (by decide))
  have image : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch s.mem :=
    (table.atCall lock.frame.1 lock.call).1
  have safe : External coreAMD64EvalDispatchBase coreAMD64EvalDispatch.size :=
    ⟨table.2.1, separate (by decide) (by decide +kernel) (by decide +kernel)⟩
  refine ⟨?_, readable (by decide)⟩
  intro i hi
  have eq := keep _ _ ⟨safe.1.field i 1 hi, safe.2.field i 1 hi⟩
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (image i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The opcode dispatch retained every stack item and updated
only the operation counter in memory. -/
structure EqualAt (hash : List UInt8) (array : Word) (items : Items)
    (next entry target : State) : Prop where
  /-- This was the same read of the two-byte suffix. -/
  read : EqualReady hash array items next entry
  /-- The linked branch and dispatch ran in sequence. -/
  route : CheckedTrace permissions entry target
  /-- The equality handler is the actual target. -/
  pc : target.pc = coreAMD64EvalScriptBase + 3342
  /-- The thread base is unchanged. -/
  tls : target.fsBase = 0x6000
  /-- The script register and interpreter frame are intact. -/
  regs : Eval.Live sp (registers 6) target.regs
  /-- The opcode register distinguishes OP_EQUALVERIFY from OP_EQUAL. -/
  opcode : target.regs 6 = 136
  /-- The counter store is the only memory change. -/
  mem : target.mem = Eval.charge entry.mem sp
  /-- Three non-push operations have been charged. -/
  count : (readLE target.mem (sp + 100#64) 4).truncate 32 = 3
  /-- All four original slots and allocations are still live. -/
  stack : MainStack permissions live target.mem sp array 4 items
  /-- The reader retains its original capacity with no current bytes. -/
  empty : Core.Output.Header target.mem (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20)
  /-- The read cursor still addresses byte 24. -/
  iter : readLE target.mem (sp + 184#64) 8 = data + 24
  /-- OP_CHECKSIG is still pending. -/
  rest : Core.ScriptRange target.mem (data + 24) (data + 25) [172]
  /-- All four original allocations still count towards the next slot. -/
  supply : Supply target.mem 4

/-- The checked mask, charge and signed jump preserve both
operands and their allocations at the comparison boundary. -/
theorem EqualReady.dispatch (h : EqualReady hash array items next entry)
    (size : hash.length = 20) : ∃ target, EqualAt hash array items next entry target := by
  obtain ⟨_, site, tls, regs, _, ok, op, cursor, vec⟩ := h.via
  obtain ⟨table, readableAt⟩ := h.frame.source.equalTable size
  have run := Eval.Equal.route (f := entry.flags) (fs := entry.fsBase) h.frame.image
    (executable (by decide) (by decide +kernel)) (readable (by decide))
    (writable (by decide) (by decide)) regs.2.1 ok h.frame.version h.active op vec.1
    h.frame.ops table (separate (by decide) (by decide +kernel) (by decide +kernel)) readableAt
  rw [← site] at run
  obtain ⟨_, target, via, pc, seg, mem, count, rsp, bp, script, opcode⟩ := run
  refine ⟨target, h, via, pc, seg.trans tls, ⟨rsp.trans regs.1, bp.trans regs.2.1,
    script.trans regs.2.2⟩, opcode, mem, count, ?_, ?_, ?_, ?_, h.supply.path via⟩
  all_goals rw [mem]
  · have away : DisjointRead (sp + 100#64) 4 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact h.stack.after (h.stack.header.after fun i hi => (away.field i 8 hi).read_store _ _)
      (fun _ _ gap => (gap _ _ (held (by decide))).read_store _ _)
  · have away : DisjointRead (sp + 100#64) 4 (sp + 288#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact vec.1.after fun i hi => (away.field i 8 hi).read_store _ _
  · simp (disch := decide) only [Eval.charge, DisjointRead.read_field, cursor]
  have away : DisjointRead (sp + 100#64) 4 (data + 24) 1 :=
    separate (by decide) (by decide) (by decide)
  apply h.rest.after
  intro i hi
  have eq := (away.field i 1 hi).read_store entry.mem (readLE entry.mem (sp + 100#64) 4 + 1)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [Eval.charge, word, BitVec.zeroExtend, BitVec.truncate] using
    congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
