import BtcLean.Impl.ISA.X86.EvalCheckerFalse
import BtcLean.Impl.ISA.X86.VerifyNullSignaturePop

/-!
  # Selecting the false vector after a null signature pop

  The no-delete jump lands four bytes beyond the usual return site.
  The stack end is already in RBX. The next block consumes the result
  byte and the stack capacity before clearing the destination.

  Checked claims:
  * The linked dispatch selects the empty vector from EvalScript +13834.
  * The first header is cleared without allocating a payload.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs array stack : Word} {s : State}

/-- The null jump bypasses the RBX reload and uses the occupied
end already in that register to select the empty result. -/
theorem selectNullFalse (mapped : Mapped base selectCode m)
    (site : base = coreAMD64EvalScriptBase + 13830)
    (ex : UserSpan p.executable base selectCode.size)
    (bp : r 5 = sp + 1840) (saved : r 3 = array)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array array (array + 96#64))
    (bit : readLE m (sp + 178#64) 1 = 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24) :
    CheckedArrives p ⟨base + 4, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 13880 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = array ∧ t.regs 13 = coreAMD64FalseVector := by
  x86_block mapped
  subst base
  simp (config := { decide := true }) only [saved, bit, ite_true, ite_false,
    put_apply, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  erw [head.2.2]
  rw [ite_eq_right (by simp)]
  refine ⟨Spend.xSlot frame (by decide),
    trivial, trivial, Spend.xSlot frame (by decide), read.field 16 8 (by decide), ?_,
    _, .refl, rfl, rfl, rfl, rfl, bp, rfl, saved, rfl⟩
  exact (show (coreAMD64EvalScriptBase + 13880).toNat < 2 ^ 47 from by decide)

/-- The caller reads its zero result byte and selects the empty
global, then clears the destination and bypasses allocation. -/
theorem startNullFalse (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (pc : s.pc = coreAMD64EvalScriptBase + 13834)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size)
    (bp : s.regs 5 = sp + 1840) (saved : s.regs 3 = array)
    (arg : readLE s.mem (sp + 160#64) 8 = stack)
    (head : Output.Header s.mem stack array array (array + 96#64))
    (bit : readLE s.mem (sp + 178) 1 = 0)
    (empty : Output.Header s.mem coreAMD64FalseVector 0 0 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (global : UserSpan p.readable coreAMD64FalseVector 24)
    (dest : UserSpan p.writable array 24) :
    CheckedArrives p s fun t =>
      t.pc = coreAMD64EvalScriptBase + 13926 ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = s.regs 12 ∧
      t.regs 3 = array ∧ t.regs 13 = coreAMD64FalseVector ∧ t.regs 1 = 0 ∧ t.regs 15 = 0 ∧
      t.mem = StackCopy.cleared s.mem array := by
  have sel := region_mapped image 13830 50
  have fetch := region_span ex (by decide +kernel : 13830 + 50 ≤ coreAMD64EvalScript.size)
  rw [← select_eq] at sel fetch
  have run := selectNullFalse (f := s.flags) (fs := s.fsBase) sel rfl fetch bp saved arg head bit
    frame read
  rw [show coreAMD64EvalScriptBase + 13830#64 + 4 = s.pc from pc.symm] at run
  obtain ⟨user, u, trace, loc, mem, tls, top, frameBase, script, dst, src⟩ := run
  rw [← mem, ← src] at empty
  rw [← src] at global
  rw [← dst] at dest
  have code := Eval.preserve trace image ex
  have hot := region_mapped code 13880 29
  have cold := region_mapped code 14072 7
  have hotEx := region_span ex (by decide +kernel : 13880 + 29 ≤ coreAMD64EvalScript.size)
  have coldEx := region_span ex (by decide +kernel : 14072 + 7 ≤ coreAMD64EvalScript.size)
  rw [← reserve_eq.1] at hot hotEx
  rw [← reserve_eq.2] at cold coldEx
  have step := clearFalse (f := u.flags) (fs := u.fsBase) hot cold rfl hotEx coldEx
    empty global dest
  rw [show coreAMD64EvalScriptBase + 13880#64 + 0 = u.pc from loc.symm] at step
  obtain ⟨_, t, steps, point, seg, rsp, rbp, kept, slot, obj, zero, length, final⟩ := step
  rw [mem, dst] at final
  exact ⟨user, t, trace.trans steps, point, seg.trans tls, rsp.trans top,
    rbp.trans frameBase, kept.trans script, slot.trans dst, obj.trans src, zero, length, final⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
