import BtcLean.Impl.ISA.RV64.WitnessStartError

/-!
  # The start of verifyWitnessProgram on RV64

  btcd's verifyWitnessProgram saves its arguments and looks at the version and
  the length of the program.

  Checked claims:
  * A version-zero program of 20 bytes needs two witness items. Then the function
    asks for the key hash script.
  * A program of 32 bytes needs at least one item, and the last item may have at
    most 10000 bytes. Then the function asks for the hash of this item.
  * Each other length is an error.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f link vm wit prog : Word}
  {n size : Nat}

/-- The function opens its frame and saves its arguments. -/
theorem opened (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f + 384)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat + 256 < (f + 384).toNat)
    (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨verify, r, m⟩ fun t =>
      t.pc = verify + word 52 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
        t.mem = puts m f [(0, 8, r 1), (0, 8, r 1), (392, 8, r 10), (416, 8, r 13),
          (408, 8, r 12), (400, 8, r 11)] := by
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 0 52
  have below : (f + 384 + -256).toNat = (f + 384).toNat - 256 := by bv_omega
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (decide_eq_true (by rw [below]; omega))]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, by simp [puts, word]⟩

/-- The engine holds a version-zero program of `size` bytes at `prog`. -/
def Known (p : Permissions) (m : Memory) (vm prog : Word) (size : Nat) : Prop :=
  Span p.readable vm 440 ∧ vm.toNat % 8 = 0 ∧ readLE m (vm + 392) 8 = prog ∧ prog ≠ 0 ∧
    readLE m (vm + 400) 8 = word size ∧ readLE m (vm + 384) 8 = 0

set_option hygiene false in
/-- Decode the tests of the version and the length up to the first test of the
witness. -/
macro "look_piece " len:num : tactic => `(tactic| (
  obtain ⟨read, lined, first, some_, long, version⟩ := known
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 52 $len
  simp only [self, first, long]
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  rv_block mapped
  simp only [self, version]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped))

/-- For a program of 20 bytes and two items the function asks for the key hash
script. -/
theorem asksKey (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (count : r 12 = 2) (known : Known p m vm prog 20) :
    CheckedArrives p ⟨verify + word 52, r, m⟩ fun t =>
      t.pc = btcdRV64PayToPubKeyHashScriptBase ∧ t.regs 1 = verify + word 100 ∧
        t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = prog ∧ t.regs 11 = 20 ∧
        t.regs 12 = readLE m (vm + 408) 8 ∧ t.mem = m := by
  look_piece 52
  rv_block mapped
  rw [count, ite_eq_right (by decide)]
  rv_block mapped
  simp only [self]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Another number of items is an error. -/
theorem miscounts (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (count : r 12 = word n) (small : n < 2 ^ 63) (other : n ≠ 2) (known : Known p m vm prog 20) :
    CheckedArrives p ⟨verify + word 52, r, m⟩ fun t =>
      t.pc = verify + word 310 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  look_piece 52
  rv_block mapped
  rw [count, ite_eq_left (by
    rw [bne_iff_ne]
    intro eq
    have : (word n).toNat = 2 := by
      rw [show word n = 2 by generalize word n = x at eq; bv_decide]
      rfl
    rw [word, BitVec.toNat_ofNat] at this
    omega)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- A program with another length is an error. -/
theorem mismeasured (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (small : size < 2 ^ 63) (one : size ≠ 20) (two : size ≠ 32) (known : Known p m vm prog size) :
    CheckedArrives p ⟨verify + word 52, r, m⟩ fun t =>
      t.pc = verify + word 968 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  have whole : (word size).toNat = size := by rw [word, BitVec.toNat_ofNat]; omega
  have a : word size ≠ 20 := fun eq => one (by rw [← whole, eq]; rfl)
  have b : word size ≠ 32 := fun eq => two (by rw [← whole, eq]; rfl)
  look_piece 318
  rw [ite_eq_left (by
    rw [bne_iff_ne]
    generalize word size = x at a
    intro eq
    exact a (by bv_decide))]
  rv_block mapped
  rw [ite_eq_left (by
    rw [bne_iff_ne]
    generalize word size = x at b
    intro eq
    exact b (by bv_decide))]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- A program of 32 bytes needs an item. -/
theorem lacks (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (count : r 12 = 0) (known : Known p m vm prog 32) :
    CheckedArrives p ⟨verify + word 52, r, m⟩ fun t =>
      t.pc = verify + word 914 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  look_piece 322
  rv_block mapped
  rv_block mapped
  rw [count, ite_eq_left (by decide)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- The address of the last row, as the function computes it. -/
theorem last_row (n : Nat) (wit x : Word) :
    word (n + 1) * 24 + (-24 + (wit + x)) = StackPush.slot wit n + x := by
  rw [BitVec.mul_comm]
  exact Timelock.seat wit n x

/-- The limit of the script length, as the function computes it. -/
theorem limit_int : (BitVec.signExtend 64 (BitVec.truncate 32 (8192 + 1808 : Word))).toInt =
    10000 := by
  decide

/-- A list that is not empty. -/
theorem word_succ (small : n < 2 ^ 31) : word (n + 1) ≠ 0 := by
  intro eq
  have := congrArg BitVec.toNat eq
  rw [word, BitVec.toNat_ofNat, show BitVec.toNat (0 : Word) = 0 from rfl] at this
  omega

/-- A last item of more than 10000 bytes is an error. -/
theorem exceeds (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (list : r 11 = wit) (count : r 12 = word (n + 1)) (small : n < 2 ^ 31)
    (known : Known p m vm prog 32)
    (row : Span p.readable (StackPush.slot wit n) 24) (align : (StackPush.slot wit n).toNat % 8 = 0)
    (length : readLE m (StackPush.slot wit n + 8) 8 = word size) (bound : size < 2 ^ 63)
    (large : 10000 < size) :
    CheckedArrives p ⟨verify + word 52, r, m⟩ fun t =>
      t.pc = verify + word 862 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  look_piece 346
  rv_block mapped
  rv_block mapped
  rw [count, ite_eq_right (by simpa using word_succ small)]
  rv_block mapped
  rw [count, list, last_row, length, limit_int, Timelock.toInt_word bound,
    ite_eq_left (decide_eq_true (by omega))]
  refine ⟨Spend.rvSlot row align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- The function keeps the last item in its frame and asks for its hash. -/
theorem asksHash {ptr cap : Word} (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (list : r 11 = wit) (count : r 12 = word (n + 1)) (small : n < 2 ^ 31)
    (known : Known p m vm prog 32)
    (row : Span p.readable (StackPush.slot wit n) 24) (align : (StackPush.slot wit n).toNat % 8 = 0)
    (holds : SliceAt m (StackPush.slot wit n) ptr (word size) cap) (short : size ≤ 10000)
    (stack : r 2 = f) (write : Span p.writable f 432) (even : f.toNat % 8 = 0)
    (away : DisjointRead f 432 (StackPush.slot wit n) 24) :
    CheckedArrives p ⟨verify + word 52, r, m⟩ fun t =>
      t.pc = btcdRV64Sha256TrampolineBase ∧ t.regs 1 = verify + word 418 ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧ t.regs 11 = word size ∧ t.regs 12 = cap ∧
        t.mem = puts m f [(160, 8, word size), (232, 8, ptr), (176, 8, cap)] := by
  obtain ⟨h1, h2, h3⟩ := holds
  look_piece 366
  rv_block mapped
  rv_block mapped
  rw [count, ite_eq_right (by simpa using word_succ small)]
  rv_block mapped
  rw [count, list, last_row, h2, limit_int, Timelock.toInt_word (by omega),
    ite_eq_right (by rw [decide_eq_true_eq]; omega)]
  refine ⟨Spend.rvSlot row align (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  have gap (o : Word) (fits : o.toNat + 8 ≤ 24) (d : Nat) (inner : d + 8 ≤ 432) (q : Memory)
      (v : Word) : readLE (storeLE 8 q (f + BitVec.ofNat 64 d) v) (StackPush.slot wit n + o) 8 =
        readLE q (StackPush.slot wit n + o) 8 := by
    have := (away.storeField d 8 inner).field o.toNat 8 fits
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this.read_store _ _
  have l1 : readLE (storeLE 8 m (f + 160) (word size)) (StackPush.slot wit n + 0) 8 = ptr :=
    (gap 0 (by decide) 160 (by decide) m (word size)).trans h1
  have l3 : readLE (storeLE 8 (storeLE 8 m (f + 160) (word size)) (f + 232) ptr)
      (StackPush.slot wit n + 16) 8 = cap := ((gap 16 (by decide) 232 (by decide) _ ptr).trans
    (gap 16 (by decide) 160 (by decide) m (word size))).trans h3
  have at0 := last_row n wit 0
  have zero (x : Word) : x + 0 = x := BitVec.add_zero x
  rw [zero] at l1
  rw [zero, zero] at at0
  simp only [stack, store64]
  row_store write even
  rw [at0, l1]
  refine ⟨slot_first 8 row align (by decide) (by decide), ?_⟩
  simp only [stack, store64]
  row_store write even
  rw [l3]
  refine ⟨Spend.rvSlot row align (by decide) (by decide) (by decide), ?_⟩
  simp only [stack, store64]
  row_store write even
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
