import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanItem

/-!
  # The x86-64 EQUALVERIFY result path

  The opcode reload is justified by the actual read and the
  writes since then. Both outcomes reach the checked R13B test.

  Checked claims:
  * The checked route reaches +18043 with the three stores and
    end updates tied to the same initialized vector.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

variable {t : State}

/-- The Boolean vector has been installed before the interpreter
branches on the low comparison byte. -/
structure BooleanPlaced (hash signature key : List UInt8) (array ptr address : Word)
    (u alloc t : State) : Prop where
  /-- This is the allocation or empty arm selected by the caller. -/
  start : AtBoolean hash signature key array ptr address u alloc
  /-- The linked interpreter checks the opcode after the copy. -/
  trace : CheckedTrace permissions alloc t
  /-- The next instruction tests R13B. -/
  pc : t.pc = coreAMD64EvalScriptBase + 18043
  /-- The thread base is unchanged. -/
  tls : t.fsBase = 0x6000
  /-- The frame and script registers survive. -/
  regs : Eval.Live sp (registers 6) t.regs
  /-- R13B records exactly the digest comparison. -/
  bit : (t.regs 13).truncate 8 = if Hash160.hash160 key = hash then 1 else 0
  /-- The vector stores and end updates are the only changes. -/
  mem : t.mem = placedBoolean alloc.mem array (decide (Hash160.hash160 key = hash))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The operation is EQUALVERIFY because the checked reader
already wrote 136. The two copied forms reach the same test. -/
theorem AtBoolean.place (start : AtBoolean hash signature key array ptr address u alloc)
    (prior : ReleasedOperands hash signature key ptr address array fresh v out u)
    (site : AtEqualVerify hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) :
    ∃ t, BooleanPlaced hash signature key array ptr address u alloc t := by
  obtain ⟨_, _, _, pushed, _, handler⟩ := site.1
  obtain ⟨_, _, _, main⟩ := handler.loaded size prior.reads
  have before (a n) (lo : DisjointRead (sp - 8) 8 a n) (span : Span live a n) :
      readLE alloc.mem a n = readLE u.mem a n :=
    start.frame _ _ lo ((prior.stack.apart span).field 48 24 (by decide)).flip
  have op : readLE u.mem (sp + 180#64) 4 = 136 := by
    have sep : DisjointRead (sp + 100#64) 4 (sp + 180#64) 4 :=
      separate (by decide) (by decide) (by decide)
    rw [prior.reads.2 _ _ (by decide), handler.mem, Eval.charge, sep.read_store]
    exact handler.read.via.2.2.2.2.2.2.1
  have head : readLE u.mem (sp + 1984#64 + 8) 8 = array + 48 := prior.stack.header.2.1
  obtain ⟨_, _, ready⟩ := start.via
  obtain ⟨t, path, pc, tls, regs, bit, mem⟩ := ready.publish start.globals pushed.1
    (prior.stack.storage.2.2.2.1.field 48 24 (by decide))
    (fun same => (start.fresh (of_decide_eq_true same)).2.1)
    ((before _ _ (separate (by decide) (by decide) (by decide)) (held (by decide))).trans main)
    ((before _ _ (separate (by decide) (by decide) (by decide)) (held (by decide))).trans head)
    ((before _ _ (separate (by decide) (by decide) (by decide)) (held (by decide))).trans op)
  exact ⟨t, start, path, pc, tls, regs, by simpa using bit, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
