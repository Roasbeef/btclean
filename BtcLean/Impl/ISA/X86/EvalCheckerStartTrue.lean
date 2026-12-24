import BtcLean.Impl.ISA.X86.EvalCheckerReserveTrue

/-!
  # Selecting the true CHECKSIG vector and reaching operator new on x86-64

  The one-byte static vector requires a separate allocation.
  The destination header is cleared before the call.

  Checked claims:
  * The true bit leads to a call with the interpreter's real saved link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {limit : Word} {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The interpreter selects the true vector and enters the linked
allocator with one byte requested and the exact cleared destination. -/
theorem startTrue (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (pc : s.pc = coreAMD64EvalScriptBase + 13830)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size)
    (bp : s.regs 5 = sp + 1840) (saved : s.regs 14 = stack)
    (arg : readLE s.mem (sp + 160#64) 8 = stack)
    (head : Output.Header s.mem stack array array limit)
    (more : array ≠ limit)
    (bit : readLE s.mem (sp + 178) 1 = 1)
    (truth : Output.Header s.mem coreAMD64TrueVector data (data + 1) (data + 1))
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (global : UserSpan p.readable coreAMD64TrueVector 24)
    (dest : UserSpan p.writable array 24) (push : UserSpan p.writable (s.regs 4 - 8) 8) :
    CheckedArrives p s fun t =>
      t.pc = coreAMD64OperatorNewBase ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 - 8 ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = s.regs 12 ∧
      t.regs 3 = array ∧ t.regs 13 = coreAMD64TrueVector ∧ t.regs 7 = 1 ∧ t.regs 15 = 1 ∧
      t.mem = storeLE 8 (StackCopy.cleared s.mem array) (s.regs 4 - 8)
        (coreAMD64EvalScriptBase + 13923) := by
  have sel := region_mapped image 13830 50
  have fetch := region_span ex (by decide +kernel : 13830 + 50 ≤ coreAMD64EvalScript.size)
  rw [← select_eq] at sel fetch
  have run := selectTrue (f := s.flags) (fs := s.fsBase) sel rfl fetch bp saved arg head more bit
    frame read
  rw [show coreAMD64EvalScriptBase + 13830#64 + 0 = s.pc from pc.symm] at run
  obtain ⟨user, u, trace, loc, mem, tls, top, frameBase, script, dst, src⟩ := run
  rw [← mem, ← src] at truth
  rw [← src] at global
  rw [← dst] at dest
  have code := Eval.preserve trace image ex
  have hot := region_mapped code 13880 46
  have hotEx := region_span ex (by decide +kernel : 13880 + 46 ≤ coreAMD64EvalScript.size)
  rw [← true_eq] at hot hotEx
  rw [← top] at push
  have step := clearTrue (f := u.flags) (fs := u.fsBase) hot rfl hotEx truth global dest push
  rw [show coreAMD64EvalScriptBase + 13880#64 + 0 = u.pc from loc.symm] at step
  obtain ⟨_, t, steps, point, seg, rsp, rbp, kept, slot, obj, one, length, final⟩ := step
  rw [mem, dst, top] at final
  rw [top] at rsp
  exact ⟨user, t, trace.trans steps, point, seg.trans tls, rsp,
    rbp.trans frameBase, kept.trans script, slot.trans dst, obj.trans src, one, length, final⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
