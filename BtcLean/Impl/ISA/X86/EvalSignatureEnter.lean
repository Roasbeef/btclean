import BtcLean.Impl.ISA.X86.EvalSignatureMark

/-!
  # Core x86-64 reaches the actual first prevector insertion

  The call is nested in the signature push operator. The signature
  header, the initially empty script and the canary are all read
  outside the 72 bytes reserved for the builder's own frame.

  Checked claims:
  * The linked operator reaches the selected marker and calls insert.
  * Its destination, insertion point and byte reference are exact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array script guard : Word} {s t : State} {n : Nat}

open Scan (Framed)

private theorem saved (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (prologue m sp r) sp 72 := by
  unfold prologue
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The callee receives the inline start twice and a reference to the
argument byte in the builder's frame. -/
structure AtInsert (sp : Word) (n : Nat) (s t : State) : Prop where
  /-- The selected copy of prevector's insertion routine is entered. -/
  pc : t.pc = coreAMD64PrevectorInsertBase
  /-- The thread base survives the prologue. -/
  tls : t.fsBase = s.fsBase
  /-- The stack pointer addresses the nested return link. -/
  top : t.regs 4 = sp - 8
  /-- Both vector arguments are retained in callee-saved registers. -/
  retained : t.regs 3 = s.regs 7 ∧ t.regs 5 = s.regs 6
  /-- Inserting into an empty script uses its base as the insertion point. -/
  args : t.regs 7 = s.regs 7 ∧ t.regs 6 = s.regs 7 ∧ t.regs 2 = sp + markerOffset n
  /-- The exact memory includes the caller saves, canary, marker and link. -/
  stores : t.mem = marked
    (storeLE 8 (prologue s.mem sp s.regs) (sp + 8) (readLE s.mem (s.fsBase + 40) 8)) sp n

/-- The original signature header and empty script select a checked
call to insert, including both prefixed cases up to 520 bytes. -/
theorem enter (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript s.mem)
    (ex : UserSpan p.executable coreAMD64BuildSignatureScriptBase
      coreAMD64BuildSignatureScript.size)
    (pc : s.pc = coreAMD64BuildSignatureScriptBase)
    (rsp : s.regs 4 = sp + 72) (write : UserSpan p.writable sp 72)
    (link : UserSpan p.writable (sp - 8) 8)
    (slot : UserSpan p.readable (s.regs 6) 16)
    (start : readLE s.mem (s.regs 6) 8 = data)
    (stop : readLE s.mem (s.regs 6 + 8) 8 = data + word n)
    (bound : n ≤ 520) (access : UserSpan p.readable (s.fsBase + 40) 8)
    (size : UserSpan p.readable (s.regs 7 + 28) 4)
    (empty : readLE s.mem (s.regs 7 + 28) 4 = 0)
    (vec : DisjointRead sp 72 (s.regs 6) 16)
    (canary : DisjointRead sp 72 (s.fsBase + 40) 8)
    (apart : DisjointRead sp 72 (s.regs 7 + 28) 4) :
    ∃ t, CheckedTrace p s t ∧ AtInsert sp n s t := by
  obtain ⟨_, u, begin, next, tls, heap, top, bx, bp, first, second⟩ :=
    save (fs := s.fsBase) (f := s.flags) code ex rsp write
  rw [addZero, ← pc] at begin
  have trace : CheckedTrace p s u := begin
  have frame : Framed s.mem u.mem sp 72 := by rw [heap]; apply saved
  have left : DisjointRead sp 72 (s.regs 6) 8 := by simpa using vec.field 0 8 (by decide)
  obtain ⟨_, v, measurePath, routePC, seg, mem, atSP, obj, caller, dest, len, zero⟩ :=
    measure (fs := u.fsBase) (f := u.flags) (guard := readLE s.mem (s.fsBase + 40) 8)
      (preserve trace code ex) ex top write first
      second slot ((frame _ _ left).trans start)
      ((frame _ _ (vec.field 8 8 (by decide))).trans stop)
      (by rw [tls]; exact frame _ _ canary) (by rw [tls]; exact access) size
      ((frame _ _ apart).trans empty) (apart.storeField 8 8 (by decide))
  rw [← next] at measurePath
  have measured := trace.trans measurePath
  obtain ⟨_, w, branch, markedPC, fs, state, regs⟩ :=
    route (fs := v.fsBase) (f := v.flags) (preserve measured code ex) ex len bound
  rw [← routePC] at branch
  have path := measured.trans branch
  obtain ⟨_, t, call, target, base, changes, sp', retained, old, dst, at', markerAt⟩ :=
    mark (fs := w.fsBase) (f := w.flags) (preserve path code ex) ex (regs.symm ▸ atSP)
      write link (regs.symm ▸ dest) (regs.symm ▸ obj.trans bx) (regs.symm ▸ zero) (regs.symm ▸ len)
  rw [← markedPC] at call
  refine ⟨t, path.trans call, target, base.trans (fs.trans (seg.trans tls)), sp',
    ⟨retained, ?_⟩, ⟨dst, at', markerAt⟩, ?_⟩
  · rw [old, regs, caller, bp]
  · rw [changes, state, mem, heap]

end BtcLean.Impl.ISA.X86.Eval.Signature
