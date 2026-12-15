import BtcLean.Impl.ISA.X86.EvalCheckerFalse

/-!
  # Rejoin the normal depth check with an empty result

  The two comparisons with the false vector select the short path.
  Its empty header still advances the occupied end by 24 bytes.

  Checked claims:
  * The false arm publishes a single empty item and reaches +638
    via the CHECKSIG opcode test.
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

variable {stack : Word}

/-- The checked path from +13926 sets the slot bounds, bypasses
the byte copy and advances the end by one empty header. -/
theorem endFalse (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (pc : s.pc = coreAMD64EvalScriptBase + 13926)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size)
    (bp : s.regs 5 = sp + 1840)
    (dst : s.regs 3 = array) (src : s.regs 13 = coreAMD64FalseVector)
    (zero : s.regs 1 = 0) (len : s.regs 15 = 0)
    (mem : s.mem = StackCopy.cleared m array)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array array (array + 96#64))
    (opcode : readLE m (sp + 180#64) 4 = 172)
    (empty : Output.Header m coreAMD64FalseVector 0 0 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (global : UserSpan p.readable coreAMD64FalseVector 24)
    (dest : UserSpan p.writable array 24) (write : UserSpan p.writable stack 24)
    (away : DisjointRead array 24 sp 1848) (other : DisjointRead array 24 stack 24)
    (outside : DisjointRead stack 24 sp 1848)
    (static : DisjointRead array 24 coreAMD64FalseVector 24) :
    CheckedArrives p s fun t =>
      t.pc = coreAMD64EvalScriptBase + 638 ∧ t.fsBase = s.fsBase ∧ t.regs 4 = s.regs 4 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = s.regs 12 ∧
      t.mem = Equal.published (initialized m array) array 0 stack 0 := by
  have before := empty.after (out := s.mem) fun i hi => by
    rw [mem]; exact clearedFrame _ _ _ _ (static.field i 8 hi)
  have code := region_mapped image 13926 40
  have fetch := region_span ex (by decide +kernel : 13926 + 40 ≤ coreAMD64EvalScript.size)
  rw [← fill_eq] at code fetch
  have run := fillFalse (f := s.flags) (fs := s.fsBase) code rfl fetch
    zero dst src len before global dest static
  rw [show coreAMD64EvalScriptBase + 13926#64 + 0 = s.pc from pc.symm] at run
  obtain ⟨user, u, trace, loc, tls, top, frameBase, script, slot, ptr, count, flags, heap⟩ := run
  rw [mem] at heap
  have keep : Scan.Framed m u.mem array 24 := heap.symm ▸ initializedFrame m array
  have loaded := Eval.preserve trace image ex
  have jmp := region_mapped loaded 14099 2
  have jmpEx := region_span ex (by decide +kernel : 14099 + 2 ≤ coreAMD64EvalScript.size)
  rw [← publish_eq.1] at jmp jmpEx
  have skip := skipFalse (r := u.regs) (fs := u.fsBase) jmp rfl jmpEx
  rw [show coreAMD64EvalScriptBase + 14099#64 + 0 = u.pc from loc.symm] at skip
  obtain ⟨_, _, path, rfl⟩ := skip
  have arg' := (keep _ _ (away.field 160 8 (by decide))).trans arg
  have op := (keep _ _ (away.field 180 4 (by decide))).trans opcode
  have last := (keep _ _ (other.field 8 8 (by decide))).trans head.2.1
  have final := region_mapped loaded 13980 35
  have finalEx := region_span ex (by decide +kernel : 13980 + 35 ≤ coreAMD64EvalScript.size)
  rw [← publish_eq.2] at final finalEx
  have go := publishFalse (f := .compare true 0 1) (fs := u.fsBase) final rfl finalEx
    (frameBase.trans bp) slot ptr count arg' last op frame read write dest away other outside
  rw [← flags] at path go
  obtain ⟨_, t, steps, point, seg, rsp, rbp, kept, after⟩ := go
  rw [heap] at after
  exact ⟨user, t, trace.trans (path.trans steps), point, seg.trans tls, rsp.trans top,
    rbp, kept.trans script, after⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
