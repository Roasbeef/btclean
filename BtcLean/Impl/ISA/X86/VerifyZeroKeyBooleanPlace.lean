import BtcLean.Impl.ISA.X86.VerifyZeroKeyBooleanRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBooleanPlace

/-!
  # Placing the Boolean above the empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The reached test uses the actual comparison result and selected allocation path.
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

variable {hash signature : List UInt8} {address array fresh : Word}
  {call result target invoked out w alloc : State}

/-- The reached comparison and operand releases lead to the Boolean
test of OP_EQUALVERIFY with the expected empty or one-byte vector. -/
theorem placeZeroKeyBoolean [supplied : Core.CallerMemory (BitVec 64)]
    (site : AtZeroKeyCompare hash signature array fresh call result target invoked)
    (prior : ZeroKeyOperands hash signature array fresh target out u)
    (size : hash.length = 20) : ∃ w alloc t, BooleanStep hash [] array u w alloc t := by
  obtain ⟨w, chosen⟩ := prior.select site.prior size
  obtain ⟨req, request⟩ := Selected.requestZeroKey chosen site.prior prior size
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
