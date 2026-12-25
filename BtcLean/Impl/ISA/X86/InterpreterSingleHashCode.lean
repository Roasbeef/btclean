import BtcLean.Impl.ISA.X86.InterpreterHashCode
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of RIPEMD160, SHA1 and SHA256 on x86-64

  Each of the three opcodes has its own copy of the same code. It
  constructs a context in the frame, writes the top element to it and
  finalizes it into the block of the result.

  Checked claims:
  * The machine steps around the three calls.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def ripemdRaw := isa_region coreAMD64EvalScript 9070 54
private def sha1Raw := isa_region coreAMD64EvalScript 9180 54
private def sha256Raw := isa_region coreAMD64EvalScript 9330 54

private def ripemdCode := ripemdRaw.val
private def sha1Code := sha1Raw.val
private def sha256Code := sha256Raw.val

private def ripemdPart : Slice := ⟨9070, ripemdCode, _, by decide +kernel, ripemdRaw.property⟩
private def sha1Part : Slice := ⟨9180, sha1Code, _, by decide +kernel, sha1Raw.property⟩
private def sha256Part : Slice := ⟨9330, sha256Code, _, by decide +kernel, sha256Raw.property⟩

/-- The opcodes with one digest, their classes and the slots of the contexts. -/
def singles : List (HashKind × Hasher × Word) :=
  [(.ripemd160, .short .ripemd160, 1088#64), (.sha1, .short .sha1, 1184#64),
    (.sha256, .sha256, 1376#64)]

variable {p : Permissions} {m : Memory} {fs sp a b o head : Word} {r : Nat → Word} {f : Flags}
  {n : Nat} {k : HashKind} {c : Hasher}

/-- The context is constructed. -/
theorem singleStart (one : (k, c, o) ∈ singles) (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) (frame : r 5 = sp + 1840#64) :
    CheckedArrives p ⟨evalEntry + word k.place, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put r 3 (sp + o)) m c.construct (evalEntry + word (k.place + 15)) t ∧
      t.regs 7 = sp + o) := by
  simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
  rcases one with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine enterSlice ripemdPart ripemdCode 0 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, frame]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩
  · refine enterSlice sha1Part sha1Code 0 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, frame]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩
  · refine enterSlice sha256Part sha256Code 0 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, frame]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The contents of the top element go to the context. -/
theorem singleWrite (one : (k, c, o) ∈ singles) (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) (at_ : r 13 = head)
    (source : UserSpan p.readable head 24) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) :
    CheckedArrives p ⟨evalEntry + word (k.place + 15), r, f, m, fs⟩ (fun t =>
      Calling sp fs r m c.write (evalEntry + word (k.place + 34)) t ∧
      t.regs 7 = r 3 ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
  rcases one with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine enterSlice ripemdPart ripemdCode 15 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, at_, begin_, end_, Counts.span, Counts.distance]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩
  · refine enterSlice sha1Part sha1Code 15 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, at_, begin_, end_, Counts.span, Counts.distance]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩
  · refine enterSlice sha256Part sha256Code 15 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, at_, begin_, end_, Counts.span, Counts.distance]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩

/-- The digest goes to the block of the result. -/
theorem singleLast (one : (k, c, o) ∈ singles) (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (first : readLE m (sp + 960#64) 8 = b) :
    CheckedArrives p ⟨evalEntry + word (k.place + 34), r, f, m, fs⟩ (fun t =>
      Calling sp fs r m c.finalize (evalEntry + word (k.place + 49)) t ∧
      t.regs 7 = r 0 ∧ t.regs 6 = b) := by
  simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
  rcases one with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine enterSlice ripemdPart ripemdCode 34 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, frame, first]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩
  · refine enterSlice sha1Part sha1Code 34 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, frame, first]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩
  · refine enterSlice sha256Part sha256Code 34 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, frame, first]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The handler goes on with the release of the top element. -/
theorem singleDone (one : (k, c, o) ∈ singles) (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + word (k.place + 49), r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 2843 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  simp only [singles, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
  rcases one with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine enterSlice ripemdPart ripemdCode 49 linked rfl (by decide) fun code ex => ?_
    x86_block code
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩
  · refine enterSlice sha1Part sha1Code 49 linked rfl (by decide) fun code ex => ?_
    x86_block code
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩
  · refine enterSlice sha256Part sha256Code 49 linked rfl (by decide) fun code ex => ?_
    x86_block code
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
