import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBooleanTest
import BtcLean.Impl.ISA.X86.EvalEqualBranch

/-!
  # The actual EQUALVERIFY decision on the flagged path

  The interpreter reads R13B after publishing the selected vector.
  The mismatch path writes to the retained error pointer before
  entering interpreter cleanup.

  Checked claims:
  * A match reaches the popstack caller at +12710.
  * A mismatch writes status 11 and reaches +1344 with null alternate bounds.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

open Core.StackItems (Items)

set_option maxRecDepth 65536

variable {b t u v : State} {ptr : Word}

open BtcLean.Impl.ISA.EvalImages

variable {hash signature key : List UInt8} {address array : Word} {entry next : State}
  {items : Items}

open Eval.Equal (decision_eq)

/-- The checked branch uses the R13B value which survived the
copy and both releases. A match jumps to the popstack caller. -/
theorem BooleanTest.choose
    (h : BooleanTest hash signature key array ptr address v u t) :
    ∃ next, CheckedTrace permissions t next ∧
      next.pc = coreAMD64EvalScriptBase + (if Hash160.hash160 key = hash then 12710 else 18052) ∧
      next.regs = t.regs ∧ next.mem = t.mem ∧ next.fsBase = t.fsBase := by
  obtain ⟨_, _, path⟩ := h.via
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped (Eval.preserve path.path path.ready.code ex) 18043 54
  have run := region_span ex (by decide +kernel : 18043 + 54 ≤ coreAMD64EvalScript.size)
  rw [← decision_eq] at code run
  have branch := Eval.Equal.branch (fs := t.fsBase) (f := t.flags)
    (decide (Hash160.hash160 key = hash)) code rfl run (by simpa using path.bit)
  rw [show coreAMD64EvalScriptBase + 18043#64 + 0 = t.pc from path.pc.symm] at branch
  simpa using branch.2

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual script error is written at the nonnull caller
pointer. Both bounds of the empty alternate stack are reloaded. -/
theorem BooleanTest.mismatch
    (h : BooleanTest hash signature key array ptr address v u t)
    (handler : EqualAt hash array items next entry v)
    (wrong : Hash160.hash160 key ≠ hash) :
    ∃ mark, CheckedTrace permissions t mark ∧ mark.pc = coreAMD64EvalScriptBase + 1344 ∧
      mark.fsBase = 0x6000 ∧ mark.regs 4 = sp ∧ mark.regs 5 = sp + 1840 ∧
      mark.regs 13 = 0 ∧ mark.regs 14 = 0 ∧ mark.regs 15 = 0 ∧
      mark.mem = storeLE 4 t.mem (registers 9) 11 := by
  obtain ⟨b, trace, site, same, mem, tls⟩ := h.choose
  rw [ite_eq_right wrong] at site
  obtain ⟨_, _, path⟩ := h.via
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped (Eval.preserve (path.path.trans trace) path.ready.code ex) 18043 54
  have run := region_span ex (by decide +kernel : 18043 + 54 ≤ coreAMD64EvalScript.size)
  rw [← decision_eq] at code run
  have fields (off : Word) (lo : 104 ≤ off.toNat) (hi : off.toNat + 8 ≤ 1856) :
      readLE b.mem (sp + off) 8 = readLE entry.mem (sp + off) 8 := by
    rw [mem, h.reads.2 _ _ hi, handler.mem, Eval.charge]
    have gap : DisjointRead (sp + 100#64) 4 (sp + 104#64) 1752 :=
      separate (by decide) (by decide) (by decide)
    have field := gap.field (off.toNat - 104) 8 (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat,
      BitVec.setWidth_eq] at field
    exact field.read_store _ _
  have marked := Eval.Equal.mismatch (f := b.flags) (fs := b.fsBase) (r := b.regs) code rfl run
    (by rw [same]; exact path.regs.1) (by rw [same]; exact path.regs.2.1)
    (readable (by decide)) ((fields _ (by decide) (by decide)).trans handler.read.frame.status)
    ⟨(fields _ (by decide) (by decide)).trans handler.read.frame.alt.1,
      (fields _ (by decide) (by decide)).trans handler.read.frame.alt.2⟩ (by decide)
    (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 18043#64 + 9 = b.pc from site.symm] at marked
  obtain ⟨_, mark, run, pc, fs, top, bp, start, no, stop, effect⟩ := marked
  exact ⟨mark, trace.trans run, pc, fs.trans (tls.trans path.tls), top, bp, start, no, stop,
    by rw [effect, mem]⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
