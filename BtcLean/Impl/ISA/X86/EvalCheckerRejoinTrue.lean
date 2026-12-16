import BtcLean.Impl.ISA.X86.EvalCheckerInlineTrue
import BtcLean.Impl.ISA.X86.EvalCheckerPublishTrue

/-!
  # Completing the x86-64 CHECKSIG true item

  The selected source supplies its byte. Only the spare header,
  allocated byte and stack end are modified.

  Checked claims:
  * The inline copy and both header updates rejoin the stack limit check.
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

/-- The one-byte true item is installed by the actual copy and header stores. -/
def putTrue (m : Memory) (array ptr stack : Word) : Memory :=
  Equal.published (storeLE 1 (Payload.sparePrepared m array ptr 1) ptr 1) array ptr stack 1

/-- The checked path from +13926 installs the returned pointer, copies
the source byte, publishes the item and reaches the stack depth check. -/
theorem endTrue {ptr stack : Word}
    (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (pc : s.pc = coreAMD64EvalScriptBase + 13926)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size)
    (bp : s.regs 5 = sp + 1840)
    (dst : s.regs 3 = array) (src : s.regs 13 = coreAMD64TrueVector)
    (target : s.regs 1 = ptr) (len : s.regs 15 = 1)
    (arg : readLE s.mem (sp + 160#64) 8 = stack)
    (head : readLE s.mem (stack + 8) 8 = array)
    (opcode : readLE s.mem (sp + 180#64) 4 = 172)
    (truth : Output.Header s.mem coreAMD64TrueVector data (data + 1) (data + 1))
    (byte : readLE s.mem data 1 = 1)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (global : UserSpan p.readable coreAMD64TrueVector 24)
    (io : UserSpan p.readable data 1 ∧ UserSpan p.writable ptr 1)
    (dest : UserSpan p.writable array 24) (write : UserSpan p.writable stack 24)
    (away : DisjointRead array 24 sp 1848) (other : DisjointRead array 24 stack 24)
    (outside : DisjointRead stack 24 sp 1848)
    (static : DisjointRead array 24 coreAMD64TrueVector 24)
    (old : DisjointRead array 24 data 1)
    (result : DisjointRead ptr 1 sp 1848) (off : DisjointRead ptr 1 stack 24) :
    CheckedArrives p s fun t =>
      t.pc = coreAMD64EvalScriptBase + 638 ∧ t.fsBase = s.fsBase ∧ t.regs 4 = s.regs 4 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = s.regs 12 ∧
      t.mem = putTrue s.mem array ptr stack := by
  have code := region_mapped image 13926 40
  have fetch := region_span ex (by decide +kernel : 13926 + 40 ≤ coreAMD64EvalScript.size)
  rw [← fill_eq] at code fetch
  have run := fillTrue (f := s.flags) (fs := s.fsBase) code rfl fetch
    target dst src len truth global dest static
  rw [show coreAMD64EvalScriptBase + 13926#64 + 0 = s.pc from pc.symm] at run
  obtain ⟨user, u, trace, loc, tls, top, frameBase, script, slot, reg, buf, count, flags, heap⟩ :=
    run
  have keep : Scan.Framed s.mem u.mem array 24 := by
    rw [heap]
    exact Payload.sparePrepared_frame _ _ _ _
  have loaded := Eval.preserve trace image ex
  have jmp := region_mapped loaded 14099 16
  have jmpEx := region_span ex (by decide +kernel : 14099 + 16 ≤ coreAMD64EvalScript.size)
  rw [← inline_eq] at jmp jmpEx
  have copy := inlineTrue (fs := u.fsBase) jmp rfl jmpEx reg buf io
  change u.flags = .compare true 1 1 at flags
  rw [show coreAMD64EvalScriptBase + 14099#64 + 0 = u.pc from loc.symm, ← flags] at copy
  obtain ⟨_, v, path, place, fs, rsp, rbp, saved, n, addr, pnt, _, same⟩ := copy
  rw [keep _ _ old, byte] at same
  have preserve (a k) (h : DisjointRead ptr 1 a k) (ha : DisjointRead array 24 a k) :
      readLE v.mem a k = readLE s.mem a k := by
    rw [same, h.read_store, keep _ _ ha]
  have arg' := (preserve _ _ (result.field 160 8 (by decide))
    (away.field 160 8 (by decide))).trans arg
  have op := (preserve _ _ (result.field 180 4 (by decide))
    (away.field 180 4 (by decide))).trans opcode
  have last := (preserve _ _ (off.field 8 8 (by decide))
    (other.field 8 8 (by decide))).trans head
  have final := region_mapped (Eval.preserve path loaded ex) 13980 35
  have finalEx := region_span ex (by decide +kernel : 13980 + 35 ≤ coreAMD64EvalScript.size)
  rw [← publish_eq.2] at final finalEx
  have go := publishTrue (f := v.flags) (fs := v.fsBase) final rfl finalEx
    (rbp.trans (frameBase.trans bp)) (addr.trans slot) pnt (n.trans count)
    arg' last op frame read write dest away other outside
  rw [show coreAMD64EvalScriptBase + 13980#64 + 0 = v.pc from place.symm] at go
  obtain ⟨_, t, steps, point, seg, top', bp', kept, after⟩ := go
  rw [same, heap] at after
  exact ⟨user, t, trace.trans (path.trans steps), point, seg.trans (fs.trans tls),
    top'.trans (rsp.trans top), bp', kept.trans (saved.trans script), after⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
