import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The exits of the stack opcodes for a missing operand on x86-64

  The compiler made one exit for each opcode. Each writes the status 17 and
  leaves the loop.

  Checked claims:
  * `Stage.exits`: every state between two steps provides the status word.
  * `ShortExit`: the exits for a missing operand write the status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow}

/-- The status word and the ends of the alternative stack. -/
structure Exits (p : Permissions) (m : Memory) (sp err altHi altLo : Word) : Prop where
  /-- The address of the status word. -/
  errAt : readLE m (sp + 152#64) 8 = err
  /-- It is not null. -/
  some : err ≠ 0
  /-- The status word can be written. -/
  write : UserSpan p.writable err 4
  /-- The start of the alternative stack. -/
  alt : readLE m (sp + 320#64) 8 = altLo
  /-- Its end. -/
  altEnd : readLE m (sp + 328#64) 8 = altHi

/-- Every state between two steps has them. -/
theorem Stage.exits (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) :
    Exits p m E.sp E.err E.altLast E.altFirst :=
  ⟨h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]), fixed.errSome,
    span_part fixed.ses.write fixed.errInside (by decide : 4 < 2 ^ 47),
    h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]),
    h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])⟩

/-- The code at this offset reports a missing operand. -/
def ShortExit (pc : Nat) : Prop :=
  ∀ {p : Permissions} {m : Memory} {fs sp err altHi altLo : Word} {r : Nat → Word} {f : Flags},
    Linked p m → StackRoom p 65760 1856 0 sp → r 4 = sp → r 5 = sp + 1840#64 →
    Exits p m sp err altHi altLo →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 pc, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17))

private def swapRaw := isa_region coreAMD64EvalScript 11459 88
private def overRaw := isa_region coreAMD64EvalScript 10067 44
private def nipRaw := isa_region coreAMD64EvalScript 11129 44
private def twoSwapRaw := isa_region coreAMD64EvalScript 10198 88
private def tuckRaw := isa_region coreAMD64EvalScript 11310 44
private def twoRotRaw := isa_region coreAMD64EvalScript 10637 88
private def threeDupRaw := isa_region coreAMD64EvalScript 10992 44
private def twoOverRaw := isa_region coreAMD64EvalScript 11041 44

private def swapCode := swapRaw.val
private def overCode := overRaw.val
private def nipCode := nipRaw.val
private def twoSwapCode := twoSwapRaw.val
private def tuckCode := tuckRaw.val
private def twoRotCode := twoRotRaw.val
private def threeDupCode := threeDupRaw.val
private def twoOverCode := twoOverRaw.val

private def swapPart : Slice := ⟨11459, swapCode, _, by decide +kernel, swapRaw.property⟩
private def overPart : Slice := ⟨10067, overCode, _, by decide +kernel, overRaw.property⟩
private def nipPart : Slice := ⟨11129, nipCode, _, by decide +kernel, nipRaw.property⟩
private def twoSwapPart : Slice := ⟨10198, twoSwapCode, _, by decide +kernel, twoSwapRaw.property⟩
private def tuckPart : Slice := ⟨11310, tuckCode, _, by decide +kernel, tuckRaw.property⟩
private def twoRotPart : Slice := ⟨10637, twoRotCode, _, by decide +kernel, twoRotRaw.property⟩
private def threeDupPart : Slice :=
  ⟨10992, threeDupCode, _, by decide +kernel, threeDupRaw.property⟩
private def twoOverPart : Slice := ⟨11041, twoOverCode, _, by decide +kernel, twoOverRaw.property⟩

/-- Run an exit for a missing operand. -/
local macro "short_exit " part:ident bytes:ident offset:num : tactic => `(tactic| (
  intro p m fs sp err altHi altLo r f linked room top frame ends
  obtain ⟨errAt, some, write, alt, altEnd⟩ := ends
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice $part $bytes $offset linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩))

/-- OP_SWAP needs two elements. -/
theorem swapExit : ShortExit 11459 := by short_exit swapPart swapCode 0

/-- OP_ROT needs three elements. -/
theorem rotExit : ShortExit 11503 := by short_exit swapPart swapCode 44

/-- OP_OVER needs two elements. -/
theorem overExit : ShortExit 10067 := by short_exit overPart overCode 0

/-- OP_NIP needs two elements. -/
theorem nipExit : ShortExit 11129 := by short_exit nipPart nipCode 0

/-- OP_2SWAP needs four elements. -/
theorem twoSwapExit : ShortExit 10198 := by short_exit twoSwapPart twoSwapCode 0

/-- OP_IFDUP needs an element. -/
theorem ifDupExit : ShortExit 10242 := by short_exit twoSwapPart twoSwapCode 44

/-- OP_TUCK needs two elements. -/
theorem tuckExit : ShortExit 11310 := by short_exit tuckPart tuckCode 0

/-- OP_2ROT needs six elements. -/
theorem twoRotExit : ShortExit 10637 := by short_exit twoRotPart twoRotCode 0

/-- OP_2DUP needs two elements. -/
theorem twoDupExit : ShortExit 10681 := by short_exit twoRotPart twoRotCode 44

/-- OP_3DUP needs three elements. -/
theorem threeDupExit : ShortExit 10992 := by short_exit threeDupPart threeDupCode 0

/-- OP_2OVER needs four elements. -/
theorem twoOverExit : ShortExit 11041 := by short_exit twoOverPart twoOverCode 0

end BtcLean.Impl.ISA.X86.Interpreter
