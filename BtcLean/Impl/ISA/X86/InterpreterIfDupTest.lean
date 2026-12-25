import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.BooleanTest
import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The test of OP_IFDUP on x86-64

  The handler looks for the first byte of the copy that is not zero. A true
  element leads to a call of the push function. A false element goes to the
  release of the copy.

  Checked claims:
  * The test agrees with the reference function `castToBool`.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (castToBool castToBool_zero_cons)

set_option maxRecDepth 65536

private def testRaw := isa_region coreAMD64EvalScript 4923 126
private def testCode := testRaw.val
private def testPart : Slice := ⟨4923, testCode, _, by decide +kernel, testRaw.property⟩

private def zeroRaw := isa_region coreAMD64EvalScript 8187 12
private def zeroCode := zeroRaw.val
private def zeroPart : Slice := ⟨8187, zeroCode, _, by decide +kernel, zeroRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec data : Word}
  {r g : Nat → Word} {f : Flags} {i left : Nat} {bytes : List UInt8}

/-- The handler calls the push function for a true element. For a false one
it goes to the release with the start of the copy in RDI. -/
def IfDupChosen (sp fs : Word) (g : Nat → Word) (m : Memory) (vec data : Word) (bit : Bool)
    (t : State) : Prop :=
  if bit then ∃ g', g' 5 = g 5 ∧ g' 12 = g 12 ∧
      Calling sp fs g' m coreAMD64StackPushBase (evalEntry + 5010) t ∧ t.regs 7 = vec ∧
      t.regs 6 = sp + 672#64
  else ∃ g', g' 5 = g 5 ∧ g' 12 = g 12 ∧ g' 14 = g 14 ∧ Reached fs sp g' 5027 m t ∧
    t.regs 7 = data

/-- The call of the push function. -/
private theorem chosenTrue (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (g5 : r 5 = g 5) (g12 : r 12 = g 12) :
    CheckedArrives p ⟨evalEntry + 4988, r, f, m, fs⟩ (IfDupChosen sp fs g m vec data true) := by
  refine enterSlice testPart testCode 65 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt]
  refine ⟨by dsimp only; decide, _, .refl, ?_⟩
  simp only [IfDupChosen, ↓reduceIte]
  exact ⟨put r 3 (sp + 672#64), by simp [put_apply, ← g5, frame], by simp [put_apply, g12],
    ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by same_regs [frame]⟩, by simp [put_apply]⟩

/-- The release after a false answer. -/
private theorem chosenFalse (top : r 4 = sp) (at_ : r 7 = data) (g5 : r 5 = g 5) (g12 : r 12 = g 12)
    (g14 : r 14 = g 14) :
    CheckedArrives p ⟨evalEntry + 5027, r, f, m, fs⟩ (IfDupChosen sp fs g m vec data false) := by
  refine ⟨by dsimp only; decide, _, .refl, ?_⟩
  simp only [IfDupChosen, Bool.false_eq_true, ↓reduceIte]
  exact ⟨r, g5, g12, g14, ⟨rfl, rfl, top, fun _ _ => rfl, rfl⟩, at_⟩

/-- The search for the first byte that is not zero. -/
private theorem ifDupLoop (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 7 = data)
    (size : r 3 = word bytes.length) (index : r 0 = word i) (same : r 2 = word i)
    (hold : r 6 = vec) (g5 : r 5 = g 5) (g12 : r 12 = g 12) (g14 : r 14 = g 14)
    (cell : readLE m (sp + 160#64) 8 = vec) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨evalEntry + 4959, r, f, m, fs⟩
      (IfDupChosen sp fs g m vec data (castToBool (bytes.drop i))) := by
  have whole := linked
  induction left generalizing i r f with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have byte := slice_byte from_ lt
    have load : UserSpan p.readable (data + word i) 1 := can.field i 1 (by omega)
    refine enterSlice testPart testCode 36 linked rfl (by decide) fun code' ex => ?_
    rw [List.drop_eq_getElem_cons lt]
    by_cases zero : bytes[i] = 0
    · have none : m (data + word i) = 0#8 := byte.trans (by rw [zero]; rfl)
      rw [zero, castToBool_zero_cons]
      x86_steps 1 code' ex room [frame, at_, size, index, same, hold, Btcd.RiscV.readByte, none,
        zeroByte, ↓reduceIte]
      have next : BitVec.zeroExtend 64 (BitVec.truncate 32 (word i + 1#64)) = word (i + 1) := by
        rw [show (1#64 : Word) = word 1 from rfl, Counts.add,
          Counts.low (n := i + 1) (by omega)]
      x86_steps 1 code' ex room [frame, at_, size, index, same, hold, next,
        Counts.value (show i + 1 < 2 ^ 64 by omega),
        Counts.value (show bytes.length < 2 ^ 64 by omega)]
      by_cases last : i + 1 < bytes.length
      · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hyp (i := i + 1) top frame at_ size rfl rfl hold g5 g12 g14 (by omega) (by omega)
      · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        refine enterSlice zeroPart zeroCode 0 whole rfl (by decide) fun code' ex => ?_
        x86_steps 2 code' ex room [frame, hold, store_same cell]
        exact chosenFalse top at_ g5 g12 g14
    · have some : bytes[i].toBitVec ≠ 0#8 := fun eq => zero (UInt8.toBitVec_inj.mp eq)
      have rest : decide (bytes.length = i + 1) = decide (bytes.drop (i + 1) = []) := by
        rw [decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [castToBool_some zero, ← rest]
      have ends := lastByte lt small
      x86_steps 2 code' ex room [frame, at_, size, index, same, hold, Btcd.RiscV.readByte, byte,
        someByte some, store_same cell, ends, Bool.false_eq_true, ↓reduceIte]
      by_cases last : bytes.length = i + 1
      · rw [show decide (bytes.length = i + 1) = true from decide_eq_true last] at ends ⊢
        x86_steps 1 code' ex room [frame, at_, size, index, ends, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        by_cases sign : bytes[i] = 0x80
        · have test := (signByte bytes[i]).trans (decide_eq_true sign)
          x86_steps 1 code' ex room [frame, at_, size, index, test, ↓reduceIte]
          rw [show decide (bytes[i] = 0x80) = true from decide_eq_true sign]
          exact chosenFalse top at_ g5 g12 g14
        · have test := (signByte bytes[i]).trans (decide_eq_false sign)
          x86_steps 1 code' ex room [frame, at_, size, index, test, Bool.false_eq_true,
            ↓reduceIte] 65
          rw [show decide (bytes[i] = 0x80) = false from decide_eq_false sign]
          exact chosenTrue whole room top frame cell g5 g12
      · rw [show decide (bytes.length = i + 1) = false from decide_eq_false last] at ends ⊢
        x86_steps 1 code' ex room [frame, at_, size, index, ends, Bool.not_false, ↓reduceIte] 65
        exact chosenTrue whole room top frame cell g5 g12

/-- The copy is tested. An empty copy skips the test. -/
theorem ifDupTest (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (at_ : r 7 = data) (size : r 3 = word bytes.length)
    (cell : readLE m (sp + 160#64) 8 = vec) (small : bytes.length ≤ 520)
    (can : bytes.length ≠ 0 → UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes) :
    CheckedArrives p
      ⟨evalEntry + BitVec.ofNat 64 (if bytes.length = 0 then 5027 else 4923), r, f, m, fs⟩
      (IfDupChosen sp fs r m vec data (castToBool bytes)) := by
  by_cases none : bytes.length = 0
  · rw [ite_eq_left none, List.length_eq_zero_iff.mp none]
    exact chosenFalse top at_ rfl rfl rfl
  rw [ite_eq_right none]
  have whole := linked
  refine enterSlice testPart testCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, cell]
  have start := ifDupLoop (r := put (put (put r 6 vec) 2 0) 0 0) (f := .logic false 0#64)
    (fs := fs) (g := r) (vec := vec) (i := 0) (left := bytes.length) (data := data) (bytes := bytes)
    whole room top frame at_ size rfl rfl rfl rfl rfl rfl cell small (can none) from_
    (by omega) (by omega)
  rw [List.drop_zero] at start
  exact start

end BtcLean.Impl.ISA.X86.Interpreter
