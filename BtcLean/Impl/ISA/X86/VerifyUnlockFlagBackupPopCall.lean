import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBooleanBranch
import BtcLean.Impl.ISA.X86.VerifyUnlockPopCall

/-!
  # The matching EQUALVERIFY case calls popstack

  The caller loads its main vector from the interpreter frame.
  The linked call leaves this pointer in the argument register
  and RBX and writes the exact interpreter return address.

  Checked claims:
  * HASH160 equality selects the call at +12710.
  * The original main vector reaches popstack with a +12725 link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

open Core.StackItems (Items)

set_option maxRecDepth 65536

variable {b t u v : State} {ptr : Word}

open BtcLean.Impl.ISA.EvalImages

variable {hash signature key : List UInt8} {address array : Word}
  {call result entry next : State} {items : Items}

open Eval.Equal (match_eq)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching key hash takes the linked call with both the stack
argument and the saved register pointing at the main vector. -/
theorem BooleanTest.invokePop
    (h : BooleanTest hash signature key array ptr address v u t)
    (handler : EqualAt hash array items next entry v) (size : hash.length = 20)
    (same : Hash160.hash160 key = hash) : ∃ pop, BooleanPop t pop := by
  obtain ⟨b, path, pc, regs, mem, tls⟩ := h.choose
  rw [ite_eq_left same] at pc
  obtain ⟨_, _, result⟩ := h.via
  obtain ⟨source, image, _, main⟩ := handler.loaded size h.reads
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped (Eval.preserve path image ex) 12710 37
  have run := region_span ex (by decide +kernel : 12710 + 37 ≤ coreAMD64EvalScript.size)
  rw [← match_eq] at code run
  have call := Eval.Equal.popCall (f := b.flags) (fs := b.fsBase) (r := b.regs)
    (sp := sp) (stack := sp + 1984#64) code rfl run (by rw [regs]; exact result.regs.1)
    (by rw [regs]; exact result.regs.2.1)
    (by rw [mem]; exact main) (readable (by decide)) (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 12710#64 + 0 = b.pc from pc.symm] at call
  obtain ⟨pop, edge, site, thread, top, bp, script, held, arg, heap⟩ := call.2
  have trace : CheckedTrace permissions t pop := path.trans edge
  rw [mem] at heap
  rw [regs] at script
  have link : readLE pop.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 12725 := by
    rw [heap, Scan.read_eight]
  have df := trace.direction.trans (result.path.direction.trans result.ready.direction)
  exact ⟨pop, trace, site, Eval.preserve trace (source.globals size).2
    (executable (by decide) (by decide +kernel)), libraryEntry top df link (by decide),
    thread.trans (tls.trans result.tls), bp, script.trans result.regs.2.2, held, arg, heap⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
