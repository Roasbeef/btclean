import BtcLean.Impl.ISA.X86.VerifyZeroKeySigReady
import BtcLean.Impl.ISA.X86.VerifyUnlockSigAt

/-!
  # OP_CHECKSIG dispatch over the empty-key stack

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The charged final opcode reaches the actual OP_CHECKSIG handler.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked dispatcher has selected the signature handler. -/
structure ZeroKeySigAt (hash : List UInt8) (array : Word) (items : Items)
    (next entry target : State) : Prop where
  /-- The final opcode came from the live script and buffer. -/
  read : ZeroKeySigReady hash array items next entry
  /-- The checked count and dispatch run on that return. -/
  trace : CheckedTrace permissions entry target
  /-- The observed handler address comes from the real table. -/
  pc : target.pc = coreAMD64EvalScriptBase + 3420
  /-- The thread base is unchanged. -/
  tls : target.fsBase = 0x6000
  /-- The script register and interpreter frame survive. -/
  regs : Eval.Live sp (registers 6) target.regs
  /-- RSI distinguishes OP_CHECKSIG from OP_CHECKSIGVERIFY. -/
  opcode : target.regs 6 = 172
  /-- The count update is the only write. -/
  mem : target.mem = Eval.charge entry.mem sp
  /-- There are now four charged opcodes. -/
  count : (readLE target.mem (sp + 100#64) 4).truncate 32 = 4
  /-- The signature and the null key remain. -/
  stack : ItemStack permissions live target.mem sp array 4 items
  /-- The empty reader still owns its buffer. -/
  empty : Core.Output.Header target.mem (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20)
  /-- The byte cursor is at the script end. -/
  iter : readLE target.mem (sp + 184#64) 8 = data + 25
  /-- The charge leaves the final opcode position unchanged. -/
  pos : readLE target.mem (sp + 108#64) 4 = readLE next.mem (sp + 108#64) 4

/-- The live dispatch table word at offset 372 transfers control to
the signature handler after charging the fourth non-push opcode. -/
theorem ZeroKeySigReady.dispatch (h : ZeroKeySigReady hash array items next entry)
    (size : hash.length = 20) : ∃ target, ZeroKeySigAt hash array items next entry target := by
  obtain ⟨_, site, tls, regs, _, ok, op, cursor, vec⟩ := h.via
  have table := (h.source.equalTable size).1
  have run := Eval.Dup.routeWithReader (i := 93) (off := 3420) (n := 3)
    (f := entry.flags) (fs := entry.fsBase) (regs := entry.regs)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    h.image (executable (by decide) (by decide +kernel)) (readable (by decide))
    (writable (by decide) (by decide)) regs.1 regs.2.1 ok h.fields.version h.fields.active
    op vec.1 h.ops (by decide) table
    (separate (by decide) (by decide +kernel) (by decide +kernel)) (readable (by decide))
  rw [← site] at run
  obtain ⟨_, target, via, pc, seg, mem, count, rsp, bp, script, opcode⟩ := run
  refine ⟨target, h, via, pc, seg.trans tls, ⟨rsp, bp, script.trans regs.2.2⟩, opcode,
    mem, count, ?_, ?_, ?_, ?_⟩
  all_goals rw [mem]
  · have away : DisjointRead (sp + 100#64) 4 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact h.stack.after (h.stack.header.after fun i hi => (away.field i 8 hi).read_store _ _)
      (fun _ _ gap => (gap _ _ (held (by decide))).read_store _ _)
  · have away : DisjointRead (sp + 100#64) 4 (sp + 288#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact vec.1.after fun i hi => (away.field i 8 hi).read_store _ _
  · simp (disch := decide) only [Eval.charge, DisjointRead.read_field, cursor]
  simp (disch := decide) only [Eval.charge, DisjointRead.read_field, h.pos]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
