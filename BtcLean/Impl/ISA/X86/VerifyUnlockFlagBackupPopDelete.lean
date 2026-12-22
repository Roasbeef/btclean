import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupPopCall
import BtcLean.Impl.ISA.X86.VerifyUnlockPopDelete

/-!
  # The matched Boolean is the byte passed to sized delete

  The linked helper reads the published third header, shrinks
  the vector and restores the call registers. Its final jump
  reuses the +12725 interpreter link.

  Checked claims:
  * The helper passes the actual one-byte allocation to sized delete.
  * Both earlier headers and the caller link are outside the writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages
open Core.StackItems (prior)

variable {hash signature key : List UInt8} {address array a : Word} {call out : State}

open Eval.Equal (afterPopRead)
variable {pop : State}

/-- On a matching comparison the popstack helper takes the nonnull
path with the actual one-byte payload and jumps to sized delete. -/
theorem BooleanTest.tailCall (h : BooleanTest hash signature key array ptr address v u t)
    (call : BooleanPop t pop)
    (same : Hash160.hash160 key = hash) :
    ∃ req, BooleanDelete array pop req := by
  have apart (a n) (area : Span live a n) : DisjointRead a n array 96 :=
    (h.pair.2.2.apart (prior _ area)).flip
  have high : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have slot := (apart (sp - 8) 8 (held (by decide))).field 48 24 (by decide)
  have main := h.header.after (out := pop.mem) fun i hi => by
    rw [call.mem]; exact (high.field i 8 hi).read_store _ _
  have item := h.item
  simp only [same, decide_true] at item
  have last := item.1.after (out := pop.mem) fun i hi => by
    rw [call.mem]; exact (slot.field i 8 hi).read_store _ _
  have spAt : pop.regs 4 = sp - 48 + 40 := call.entry.1
  have step := Eval.Equal.popStack (p := permissions) (f := pop.flags)
    (r := pop.regs) (fs := pop.fsBase) (low := sp - 48) (ptr := Core.SequencePool.payload 2)
    call.code (executable (by decide) (by decide +kernel)) spAt call.saved call.arg
    main last (by decide) (writable (by decide) (by decide)) (readable (by decide))
    (writable (by decide) (by decide)) (readable (by decide)) h.pair.2.2.1.2.1
    (by rw [call.tls]; exact readable (by decide))
    (separate (by decide) (by decide) (by decide))
    (by rw [call.tls]; exact separate (by decide) (by decide) (by decide))
    (apart _ _ (held (by decide)))
    (by rw [call.tls]; exact separate (by decide) (by decide) (by decide))
    (apart _ _ (held (by decide)))
  rw [show coreAMD64PopStackBase + 0 = pop.pc from call.pc.symm] at step
  obtain ⟨req, trace, pc, tls, mem, top, stack, bp, script, arg, len⟩ := step.2
  have link := call.entry.2.2.2.2.1
  rw [call.entry.1] at link
  have returnAt : readLE req.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 12725 := by
    rw [mem]
    exact (afterPopRead (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans link
  exact ⟨req, trace, pc, libraryEntry top
    (trace.direction.trans call.entry.2.2.1) returnAt (by decide),
    tls.trans call.tls, bp.trans call.bp, stack, script.trans call.script, arg, len, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
