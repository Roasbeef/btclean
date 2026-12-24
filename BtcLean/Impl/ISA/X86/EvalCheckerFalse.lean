import BtcLean.Impl.ISA.X86.EvalCheckerPublish

/-!
  # The empty CHECKSIG result reaches the publication block

  The two comparisons see the same linked object. The first
  zero selects the cold branch and the second skips copying.

  Checked claims:
  * The length-zero route starts at the second delete return and
    reaches +13980 with the three initialized words.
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

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {stack limit : Word}

/-- The two batches of stores clear the old first slot. -/
def initialized (m : Memory) (slot : Word) : Memory :=
  Payload.sparePrepared (StackCopy.cleared m slot) slot 0 0

/-- The three null pointers occupy exactly the free header. -/
theorem clearedFrame (m : Memory) (slot : Word) :
    Scan.Framed m (StackCopy.cleared m slot) slot 24 := by
  unfold StackCopy.cleared
  iterate 3 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- All addresses outside the first slot are unchanged across both
initializations, including the stack object and the false global. -/
theorem initializedFrame (m : Memory) (slot : Word) :
    Scan.Framed m (initialized m slot) slot 24 :=
  fun a k gap => (Payload.sparePrepared_frame _ _ _ _ a k gap).trans (clearedFrame m slot a k gap)

/-- The caller reads its zero result byte and selects the empty
global, then clears the destination and bypasses allocation. -/
theorem startFalse (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (pc : s.pc = coreAMD64EvalScriptBase + 13830)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size)
    (bp : s.regs 5 = sp + 1840) (saved : s.regs 14 = stack)
    (arg : readLE s.mem (sp + 160#64) 8 = stack)
    (head : Output.Header s.mem stack array array limit)
    (more : array ≠ limit)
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
  have run := selectFalse (f := s.flags) (fs := s.fsBase) sel rfl fetch bp saved arg head more bit
    frame read
  rw [show coreAMD64EvalScriptBase + 13830#64 + 0 = s.pc from pc.symm] at run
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
