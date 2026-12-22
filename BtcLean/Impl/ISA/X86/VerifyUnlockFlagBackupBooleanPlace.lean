import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupComparePath
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanItem

/-!
  # The checked EQUALVERIFY Boolean on the flagged path

  The two operand releases leave a free slot. The interpreter
  selects the initialized true or false vector and allocates one
  byte only on the matching branch. These decisions do not need
  any assumption about the verifier's separate backup vector.

  Checked claims:
  * The actual comparison selects the empty or one-byte result.
  * The checked copy and publication reach the Boolean test at +18043.
  * The opcode used by that test remains the original OP_EQUALVERIFY.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)

variable {hash signature key : List UInt8} {address array fresh : Word}
  {call result target invoked out w alloc : State}

/-- The linked Boolean selector, optional allocation, copy and
publication reach the test with exactly the comparison result. -/
structure BooleanStep (hash key : List UInt8) (array : Word) (u w alloc t : State) : Prop where
  /-- The selector reads the comparison preserved through both deletes. -/
  select : Selected (decide (Hash160.hash160 key = hash)) array u w
  /-- A matching pair uses the one-byte allocation, a mismatch the empty branch. -/
  ready : BooleanReady (decide (Hash160.hash160 key = hash)) array w alloc
  /-- The two static vectors still have their initialized values. -/
  globals : BooleanData alloc.mem
  /-- The checked copy ends at the R13B test. -/
  path : CheckedTrace permissions alloc t
  /-- The next instruction is the comparison-result branch. -/
  pc : t.pc = coreAMD64EvalScriptBase + 18043
  /-- The interpreter retains its thread base. -/
  tls : t.fsBase = 0x6000
  /-- The frame and locking script registers are unchanged. -/
  regs : Eval.Live sp (registers 6) t.regs
  /-- The low byte of R13 still identifies exactly the equality case. -/
  bit : (t.regs 13).truncate 8 = if Hash160.hash160 key = hash then 1 else 0
  /-- The selected vector and new end pointer were published. -/
  mem : t.mem = placedBoolean alloc.mem array (decide (Hash160.hash160 key = hash))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached comparison and operand releases lead to the Boolean
test of OP_EQUALVERIFY with the expected empty or one-byte vector. -/
theorem placeBoolean
    (site : AtCompare hash signature key ptr address array fresh call result target invoked)
    (prior : ReleasedOperands hash signature key ptr address array fresh target out u)
    (size : hash.length = 20) : ∃ w alloc t, BooleanStep hash key array u w alloc t := by
  obtain ⟨w, chosen⟩ := prior.select site.prior size
  obtain ⟨req, request⟩ := chosen.request site.prior prior size
  obtain ⟨alloc, ready⟩ := request.prepare chosen
  have before (a n) (lo : DisjointRead (sp - 8) 8 a n) (span : Span live a n) :
      readLE alloc.mem a n = readLE u.mem a n := by
    rw [ready.frame _ _ lo ((prior.stack.apart span).field 48 24 (by decide)).flip, chosen.mem]
  obtain ⟨_, _, _, pushed, _, handler⟩ := site.prior.1
  obtain ⟨source, _, _, main⟩ := handler.loaded size prior.reads
  have current : Source hash alloc.mem := source.after fun _ _ h =>
    before _ _ (h.2.storeField 4096 8 (by decide)) h.1.1
  have op : readLE u.mem (sp + 180#64) 4 = 136 := by
    have sep : DisjointRead (sp + 100#64) 4 (sp + 180#64) 4 :=
      separate (by decide) (by decide) (by decide)
    rw [prior.reads.2 _ _ (by decide), handler.mem, Eval.charge, sep.read_store]
    exact handler.read.via.2.2.2.2.2.2.1
  have head : readLE u.mem (sp + 1984#64 + 8) 8 = array + 48 := prior.stack.header.2.1
  have room := (prior.earlier.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
  have globals := (current.globals size).1
  obtain ⟨t, path, pc, tls, regs, bit, mem⟩ := ready.publish globals pushed.1
    (prior.stack.storage.2.2.2.1.field 48 24 (by decide))
    (fun _ => (room.payloadFresh access (by simp) (show 1 ≤ 520 by decide)).2.1)
    ((before _ _ (separate (by decide) (by decide) (by decide)) (held (by decide))).trans main)
    ((before _ _ (separate (by decide) (by decide) (by decide)) (held (by decide))).trans head)
    ((before _ _ (separate (by decide) (by decide) (by decide)) (held (by decide))).trans op)
  exact ⟨w, alloc, t, chosen, ready, globals, path, pc, tls, regs, by simpa using bit, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
