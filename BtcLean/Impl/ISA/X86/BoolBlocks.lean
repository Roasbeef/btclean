import BtcLean.Impl.ISA.X86.StackMethod
import BtcLean.Script.Bool

/-!
  # The blocks of btcd's PopBool on x86-64

  PopBool calls nipN with the index zero. Then it looks for the first byte of
  the item that is not zero. A stack item is false if there is none, or if it is
  the last byte and has the value 0x80, which is the negative zero.
-/

namespace BtcLean.Impl.ISA.X86.PopBool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64PopBoolBase

/-- The frame of the method. -/
abbrev layout : Layout := ⟨24, 8⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link ptr : Word}
  {depth slots cost n i : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {rs : List (Word × Nat)} {s : State} {b : UInt8} {bytes : List UInt8}

/-- The method opens its frame and asks nipN for the top item. -/
theorem opens
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(24, 8, link)] cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64PopBool)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 24) g s) (at_ : s.regs 0 = stk) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots [(24, 8, link)] cost xs m ∧
      Enters btcdAMD64NipNBase (here + 22) sp g m u ∧ u.regs 0 = stk ∧
      ((u.regs 3).truncate 32).toInt = 0 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 24 16 [(24, 8, link)]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, b.turn h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, at_, rfl⟩

/-- The method returns the error of nipN. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopBool)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 22) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧ u.mem = s.mem ∧
      u.regs 3 = s.regs 7 ∧ u.regs 1 = s.regs 6 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 24 8 link
  refine from_pc run.pc ?_
  go_step text 48 run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text 48 run [ret, BitVec.add_assoc]
  exact ⟨k.get user 16 8 (by decide), k.get user 24 8 (by decide),
    by rwa [show readLE s.mem (sp + 24#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The method has the item and starts at its first byte. -/
theorem starts (b : Stage p H layout rs sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopBool)) (run : Runs (here + 22) sp g s)
    (fine : s.regs 7 = 0) :
    CheckedArrives p s fun u => Runs (here + 48) sp g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧ u.regs 1 = word 0 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 48 run [fine]
  rw [ite_eq_right (by decide)]
  go_step text 48 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl, rfl, rfl⟩

/-- All bytes are zero, and the method returns false. -/
theorem ends (b : Stage p H layout rs sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopBool)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 48) sp g s) (size : s.regs 3 = word n)
    (index : s.regs 1 = word n) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧ u.mem = s.mem ∧
      u.regs 0 = 0 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 24 8 link
  refine from_pc run.pc ?_
  go_step text 48 run [size, index]
  rw [ite_eq_left (by simp)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 16 8 (by decide), k.get user 24 8 (by decide),
    by rwa [show readLE s.mem (sp + 24#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The next index. -/
theorem count_up (i : Nat) : word i + 1 = word (i + 1) := (BitVec.ofNat_add i 1).symm

/-- The test of a byte. -/
theorem test_byte (b : UInt8) : (((((b.toBitVec.zeroExtend 64).truncate 8 : BitVec 8).signExtend
    64).truncate 32 : BitVec 32).zeroExtend 64 == (0 : Word)) = (b == 0) := by
  obtain ⟨b⟩ := b
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toBitVec_inj]
  change _ ↔ b = 0#8
  constructor <;> intro h
  · change ((((b.zeroExtend 64).truncate 8 : BitVec 8).signExtend 64).truncate 32 :
      BitVec 32).zeroExtend 64 = 0#64 at h
    bv_decide
  subst h
  rfl

/-- The test of the last byte. -/
theorem last_byte (some' : b ≠ 0) : (!b.toBitVec.zeroExtend 64 <<< 56 ==
    (-128 : BitVec 8).zeroExtend 64 <<< 56) = castToBool [b] := by
  have test : (b.toBitVec.zeroExtend 64 <<< 56 == (-128 : BitVec 8).zeroExtend 64 <<< 56) =
      (b == 0x80) := by
    obtain ⟨b⟩ := b
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toBitVec_inj]
    change _ ↔ b = 128#8
    constructor <;> intro h
    · bv_decide
    subst h
    rfl
  rw [test, beq_eq_decide]
  simp [castToBool, some']

/-- The method looks at one byte. It goes on after a zero, and otherwise it
returns the value of the item. -/
theorem looks (b' : Stage p H layout rs sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopBool)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 48) sp g s) (at_ : s.regs 0 = ptr)
    (size : s.regs 3 = word n) (index : s.regs 1 = word i) (small : n < 2 ^ 63)
    (more : i + (bytes.length + 1) = n) (read : Span p.readable ptr n)
    (byte : s.mem (ptr + word i) = b.toBitVec) :
    CheckedArrives p s fun u => u.mem = s.mem ∧
      (b = 0 ∧ Runs (here + 48) sp g u ∧ u.regs 0 = ptr ∧ u.regs 3 = word n ∧
          u.regs 1 = word (i + 1) ∨
        b ≠ 0 ∧ Runs link (sp + word 32) g u ∧
          u.regs 0 = (if castToBool (b :: bytes) then 1 else 0) ∧ u.regs 3 = 0) := by
  have ex := code.1
  have k := b'.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 24 8 link
  refine from_pc run.pc ?_
  go_step text 48 run [size, index, at_]
  have less : ¬(word n).toInt ≤ (word i).toInt := by
    rw [word_int small, word_int (by omega)]
    omega
  rw [ite_eq_right (by simpa using less)]
  go_step text 48 run [size, index, at_]
  have value : readLE s.mem (ptr + word i) 1 = b.toBitVec.zeroExtend 64 := by rw [readByte, byte]
  refine ⟨user.read (read.field i 1 (by omega)), ?_⟩
  rw [value, test_byte]
  by_cases zero : b = 0
  · rw [ite_eq_left (by simpa using zero)]
    go_step text 48 run [size, index, at_]
    exact ⟨by dsimp only; decide, _, .refl, rfl,
    .inl ⟨zero, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, at_, size,
      count_up i⟩⟩
  rw [ite_eq_right (by simpa using zero)]
  go_step text 48 run [size, index, at_]
  have last : (!word i == word n + -1) = !decide (bytes = []) := by
    rw [← more, Bool.not_inj_iff, beq_eq_decide]
    refine decide_eq_decide.mpr ?_
    rw [← List.length_eq_zero_iff, ← BitVec.toNat_inj, word, word]
    bv_omega
  rw [last]
  by_cases tail : bytes = []
  · subst tail
    rw [ite_eq_right (by simp)]
    go_step text 48 run [size, index, at_]
    rw [show (!b.toBitVec.zeroExtend 64 <<< 56 == (-128 : BitVec 8).zeroExtend 64 <<< 56) =
      castToBool [b] from last_byte zero]
    by_cases value : castToBool [b]
    · rw [ite_eq_left value]
      go_step text 48 run []
      go_step text 48 run [ret, BitVec.add_assoc]
      exact ⟨k.get user 16 8 (by decide), k.get user 24 8 (by decide),
        by rwa [show readLE s.mem (sp + 24#64) 8 = link from ret],
        .inr ⟨zero, ⟨ret, rfl, run.thread, run.low, run.high⟩, by rw [ite_eq_left value]; rfl⟩⟩
    rw [ite_eq_right value]
    go_step text 48 run []
    go_step text 48 run [ret, BitVec.add_assoc]
    exact ⟨k.get user 16 8 (by decide), k.get user 24 8 (by decide),
      by rwa [show readLE s.mem (sp + 24#64) 8 = link from ret],
      .inr ⟨zero, ⟨ret, rfl, run.thread, run.low, run.high⟩, by rw [ite_eq_right value]; rfl⟩⟩
  rw [ite_eq_left (by simpa using tail)]
  go_step text 48 run []
  go_step text 48 run [ret, BitVec.add_assoc]
  exact ⟨k.get user 16 8 (by decide), k.get user 24 8 (by decide),
    by rwa [show readLE s.mem (sp + 24#64) 8 = link from ret],
    .inr ⟨zero, ⟨ret, rfl, run.thread, run.low, run.high⟩, by
      rw [ite_eq_left (by simp [castToBool, zero, tail])]; rfl⟩⟩

end BtcLean.Impl.ISA.X86.PopBool
