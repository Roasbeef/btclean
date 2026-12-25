import BtcLean.Impl.ISA.CoreOpcodeImages
import BtcLean.Impl.ISA.X86.InterpreterMultiCounts
import BtcLean.Impl.ISA.X86.InterpreterMultiPieces

/-!
  # The entry of CHECKMULTISIG on x86-64

  Checked claims:
  * The machine steps up to the first number and of the two tests before it.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out err version alt altEnd : Word}
  {r : Nat → Word} {f : Flags} {count : Nat}

/-- The register part of an error exit. Core only clears the low byte of the
result register. The code before the exit loads both ends of the alternative
stack. -/
def Fell (fs sp script alt altEnd : Word) (m : Memory) (t : State) : Prop :=
  t.pc = evalEntry + 1344 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
  t.regs 12 = script ∧ t.regs 13 = altEnd ∧ t.regs 15 = alt ∧ (t.regs 14).truncate 8 = 0#8 ∧
  t.mem = m

/-- What the error exits read from the frame. -/
structure Exits (p : Permissions) (m : Memory) (sp err alt altEnd : Word) : Prop where
  /-- The slot of the status pointer. -/
  errAt : readLE m (sp + 152#64) 8 = err
  /-- The pointer is not null. -/
  some : err ≠ 0
  /-- The status word can be written. -/
  write : UserSpan p.writable err 4
  /-- It is not in the frame. -/
  far : DisjointRead err 4 (sp - BitVec.ofNat 64 65760) 67616
  /-- The start of the alternative stack. -/
  altAt : readLE m (sp + 320#64) 8 = alt
  /-- The end of the alternative stack. -/
  altEndAt : readLE m (sp + 328#64) 8 = altEnd

/-- Stores to other slots do not matter for the exits. -/
theorem Exits.changes {heap : Memory} {os : List (Word × Nat)} (h : Exits p m sp err alt altEnd)
    (keep : Changes (spots sp os) m heap)
    (gap : ∀ o ∈ os, SlotsApart o (152#64, 8) ∧ SlotsApart o (320#64, 8) ∧
      SlotsApart o (328#64, 8)) : Exits p heap sp err alt altEnd := by
  have cell (o : Word) (sep : ∀ z ∈ os, SlotsApart z (o, 8)) :
      readLE heap (sp + o) 8 = readLE m (sp + o) 8 :=
    keep.read (Clear.apart (r := (sp + o, 8)) (List.forall_mem_map.mpr
      fun z mem => (sep z mem).spots))
  exact ⟨(cell _ fun z mem => (gap z mem).1).trans h.errAt, h.some, h.write, h.far,
    (cell _ fun z mem => (gap z mem).2.1).trans h.altAt,
    (cell _ fun z mem => (gap z mem).2.2).trans h.altEndAt⟩

/-- The exits for an empty stack and for tapscript. -/
theorem exitDeep (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (out_ : Exits p m sp err alt altEnd)
    (o c : Nat) (place : (o, c) ∈ [(10286, 17), (10330, 49)]) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, f, m, fs⟩
      (Fell fs sp (r 12) alt altEnd (storeLE 4 m err (word c))) := by
  obtain ⟨errAt, some, write, far, altAt, altEndAt⟩ := out_
  have null : (err == 0#64) = false := by simpa using some
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at place
  rcases place with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine enterPart .deep 0 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, altAt, altEndAt, null, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩
  · refine enterPart .deep 44 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, altAt, altEndAt, null, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩

/-- The stack is not empty, and the first number is read. -/
theorem enter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (versionAt : readLE m (sp + 168#64) 4 = version) (legacy : version = 0 ∨ version = 1)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (small : count < 2 ^ 20) (minimal : readLE m (sp + 67#64) 1 = 0)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 3502, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(56#64, 8)]) m heap ∧
      if count = 0 then Fell fs sp (r 12) alt altEnd (storeLE 4 heap err 17) t
      else Calling sp fs (put r 3 0) heap coreAMD64ReadNumberBase (evalEntry + 3591) t ∧
        t.regs 7 = sp + 272#64 ∧ t.regs 6 = out + word (24 * (count - 1)) ∧ t.regs 2 = 0 ∧
        t.regs 1 = 4) := by
  have full := linked
  have ex := (linked_part linked .count).2
  replace linked := (linked_part linked .count).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 3502 = Part.count.base + 0 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have script : (BitVec.zeroExtend 64 (BitVec.truncate 32 version) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = false := by
    rcases legacy with rfl | rfl <;> decide
  x86_steps 2 linked ex room [top, frame, versionAt, vecAt, first, last, Counts.span,
    Counts.distance, minimal, script, Bool.false_eq_true, ↓reduceIte]
  have built : Changes (spots sp [(56#64, 8)]) m
      (storeLE 8 m (sp + 56#64) (out + word (24 * count))) := by spot_changes
  have now := full.changes built (List.forall_mem_singleton.mpr (room.store 56#64 8 (by decide)))
  have sign := signedZero (n := count) (by omega)
  x86_steps 1 linked ex room [top, frame, minimal, Counts.distance, quotientLow
    (show count < 2 ^ 32 by omega), sign]
  by_cases none : count = 0
  · simp only [none, decide_true, ↓reduceIte]
    subst none
    exact joinPath (exitDeep (o := 10286) (c := 17) now room (by exact top) (by exact frame)
      (out_.changes built (by decide)) (by simp)) (by decide) fun t done => ⟨_, built, done⟩
  · simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, frame, minimal]
    have back : out + (word (24 * count) + 18446744073709551592#64) =
        out + word (24 * (count - 1)) := by
      obtain ⟨j, rfl⟩ : ∃ j, count = j + 1 := ⟨count - 1, by omega⟩
      rw [show 24 * (j + 1) = 24 * j + 24 by ring, ← Counts.add, Nat.add_sub_cancel,
        BitVec.add_assoc]
      exact congrArg (out + ·) (BitVec.add_zero _)
    refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, ?_⟩, rfl, back, rfl, rfl⟩
    simp [calleeSaved, put_apply]

/-- The other error exits before the script code is copied. -/
theorem exitCount (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (out_ : Exits p m sp err alt altEnd)
    (o c : Nat) (place : (o, c) ∈ [(8199, 9), (17643, 6), (17462, 17), (17395, 8)]) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, f, m, fs⟩
      (Fell fs sp (r 12) alt altEnd (storeLE 4 m err (word c))) := by
  obtain ⟨errAt, some, write, far, altAt, altEndAt⟩ := out_
  have null : (err == 0#64) = false := by simpa using some
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at place
  rcases place with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine enterPart .keys 0 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, altAt, altEndAt, null, Bool.false_eq_true,
      StackReads.beyondTop far, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩
  · refine enterPart .many 0 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, altAt, altEndAt, null, Bool.false_eq_true,
      StackReads.beyondTop far, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩
  · refine enterPart .walk 654 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, altAt, altEndAt, null, Bool.false_eq_true,
      StackReads.beyondTop far, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩
  · refine enterPart .walk 587 linked (by decide) fun code ex => ?_
    simp only [Part.image] at code ex
    x86_steps 3 code ex room [top, frame, errAt, altAt, altEndAt, null, Bool.false_eq_true,
      StackReads.beyondTop far, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter.Multi
