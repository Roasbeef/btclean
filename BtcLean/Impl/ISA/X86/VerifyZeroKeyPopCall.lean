import BtcLean.Impl.ISA.X86.VerifyZeroKeyBooleanBranch
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupPopCall

/-!
  # The first matching Boolean pop

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The linked pop requests the one-byte vector on a comparison match.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

open Core.StackItems (Items)

set_option maxRecDepth 65536

variable {b t u v : State} {ptr : Word}

open BtcLean.Impl.ISA.EvalImages

variable {hash signature : List UInt8} {address array : Word}
  {call result entry next : State} {items : Items}

open Eval.Equal (match_eq)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching key hash takes the linked call with both the stack
argument and the saved register pointing at the main vector. -/
theorem ZeroKeyBooleanTest.invokePop
    (h : ZeroKeyBooleanTest hash signature array v u t)
    (handler : ZeroKeyEqualAt hash array items next entry v) (size : hash.length = 20)
    (same : Hash160.hash160 [] = hash) : ∃ pop, BooleanPop t pop := by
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
