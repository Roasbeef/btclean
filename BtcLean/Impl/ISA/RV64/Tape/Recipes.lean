import BtcLean.Impl.ISA.RV64.WideMachine
import BtcLean.Impl.ISA.Tape.Recipe

/-!
  # Recipes of the RV64 instructions

  Checked claims:
  * An instruction with a recipe writes the value of the recipe to its register.
  * A branch is taken if the value of its condition is not zero, or for some branches if it is.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Word State Instruction execute)
open BtcLean.Impl.ISA.Tape

/-- The low half of a word, extended by its sign. -/
def low (a : Recipe) : Recipe := .op .rightSigned (.op .left a (.num 32)) (.num 32)

/-- The register and the recipe of an instruction without an access to memory. -/
def recipe : Instruction → Option (Nat × Recipe)
  | .addi d a v => some (d, .op .add (.reg a) (.num v.toNat))
  | .addiw d a v => some (d, low (.op .add (.reg a) (.num v.toNat)))
  | .addw d a b => some (d, low (.op .add (.reg a) (.reg b)))
  | .subw d a b => some (d, low (.op .sub (.reg a) (.reg b)))
  | .sub d a b => some (d, .op .sub (.reg a) (.reg b))
  | .mul d a b => some (d, .op .mul (.reg a) (.reg b))
  | .mulw d a b => some (d, low (.op .mul (.reg a) (.reg b)))
  | .mulhu d a b => some (d, .op .high (.reg a) (.reg b))
  | .lui d v => some (d, .num v.toNat)
  | .add d a b => some (d, .op .add (.reg a) (.reg b))
  | .andi d a v => some (d, .op .and (.reg a) (.num v.toNat))
  | .xori d a v => some (d, .op .xor (.reg a) (.num v.toNat))
  | .ori d a v => some (d, .op .or (.reg a) (.num v.toNat))
  | .sltiu d a v => some (d, .op .less (.reg a) (.num v.toNat))
  | .slt d a b => some (d, .op .lessSigned (.reg a) (.reg b))
  | .sltu d a b => some (d, .op .less (.reg a) (.reg b))
  | .band d a b => some (d, .op .and (.reg a) (.reg b))
  | .bor d a b => some (d, .op .or (.reg a) (.reg b))
  | .bxor d a b => some (d, .op .xor (.reg a) (.reg b))
  | .slli d a n => match Nat.blt n 64 with
    | true => some (d, .op .left (.reg a) (.num n))
    | false => none
  | .srli d a n => match Nat.blt n 64 with
    | true => some (d, .op .right (.reg a) (.num n))
    | false => none
  | .srai d a n => match Nat.blt n 64 with
    | true => some (d, .op .rightSigned (.reg a) (.num n))
    | false => none
  | .slliw d a n => match Nat.blt n 32 with
    | true => some (d, .op .rightSigned (.op .left (.reg a) (.num (32 + n))) (.num 32))
    | false => none
  | .srliw d a n => match Nat.blt n 32 && Nat.blt 0 n with
    | true => some (d, .op .right (.op .left (.reg a) (.num 32)) (.num (32 + n)))
    | false => none
  | .sraiw d a n => match Nat.blt n 32 with
    | true => some (d, .op .rightSigned (.op .left (.reg a) (.num 32)) (.num (32 + n)))
    | false => none
  | .sll d a b => some (d, .op .left (.reg a) (.reg b))
  | .srl d a b => some (d, .op .right (.reg a) (.reg b))
  | .sra d a b => some (d, .op .rightSigned (.reg a) (.reg b))
  | .sllw d a b => some (d, low (.op .left (.reg a) (.op .and (.reg b) (.num 31))))
  | .sraw d a b => some (d, .op .rightSigned (low (.reg a)) (.op .and (.reg b) (.num 31)))
  | _ => none

/-- The recipe of an added instruction. -/
def recipeExtra : Wide.Extra → Option (Nat × Recipe)
  | .mulh d a b => some (d, .op .highSigned (.reg a) (.reg b))
  | .slti d a v => some (d, .op .lessSigned (.reg a) (.num v.toNat))
  | .sllw d a b => some (d, low (.op .left (.reg a) (.op .and (.reg b) (.num 31))))
  | .srlw d a b => some (d, low (.op .right (.op .right (.op .left (.reg a) (.num 32)) (.num 32))
      (.op .and (.reg b) (.num 31))))
  | .sraw d a b => some (d, .op .rightSigned (low (.reg a)) (.op .and (.reg b) (.num 31)))
  | _ => none

/-- The condition of a branch, its value if the branch is taken, and the distance. -/
def branch : Instruction → Option (Recipe × Bool × Word)
  | .beq a b v => some (.op .equal (.reg a) (.reg b), true, v)
  | .bne a b v => some (.op .equal (.reg a) (.reg b), false, v)
  | .bltu a b v => some (.op .less (.reg a) (.reg b), true, v)
  | .bgeu a b v => some (.op .less (.reg a) (.reg b), false, v)
  | .blt a b v => some (.op .lessSigned (.reg a) (.reg b), true, v)
  | .bge a b v => some (.op .lessSigned (.reg a) (.reg b), false, v)
  | _ => none

variable {p : Permissions} {u : State} {op : Instruction} {width d : Nat} {e : Recipe}
  {taken : Bool} {v : Word}

private theorem num_eq (v : Word) : BitVec.ofNat 64 v.toNat = v := by simp

private theorem count_eq {n : Nat} (h : Nat.blt n 64 = true) :
    (BitVec.ofNat 64 n).toNat % 64 = n := by
  have := Nat.blt_eq.mp h
  rw [BitVec.toNat_ofNat]
  omega

private theorem bit_ite (c : Prop) [Decidable c] :
    (if c then 1 else 0 : Word) = bit (decide c) := by
  by_cases h : c <;> simp [h, bit]

private theorem low_eq (x : Word) :
    (x.truncate 32).signExtend 64 = (x <<< 32).sshiftRight 32 := by
  change (x.setWidth 32).signExtend 64 = _
  bv_decide

private theorem six (x : Word) : (x &&& 63).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 6

private theorem five (x : Word) : (x &&& 31).toNat % 64 = (x &&& 31).toNat ∧
    (x &&& 31).toNat < 32 := by
  have : (x &&& 31).toNat = x.toNat % 32 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 5
  omega

/-- The recipe computes the low half with its sign. -/
theorem low_value (e : Recipe) (r : Nat → Word) :
    ((e.value r).truncate 32).signExtend 64 = (low e).value r := low_eq _

private theorem less_eq (x y : Word) :
    (if x.toNat < y.toNat then 1 else 0 : Word) = Binary.less.apply x y := by
  rw [bit_ite]
  change _ = bit (Nat.blt _ _)
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]

private theorem shift_left {x : Word} {n : Nat} (h : Nat.blt n 64 = true) :
    x <<< n = Binary.left.apply x (BitVec.ofNat 64 n) := by
  change _ = x <<< ((BitVec.ofNat 64 n).toNat % 64)
  rw [count_eq h]

private theorem shift_right {x : Word} {n : Nat} (h : Nat.blt n 64 = true) :
    x >>> n = Binary.right.apply x (BitVec.ofNat 64 n) := by
  change _ = x >>> ((BitVec.ofNat 64 n).toNat % 64)
  rw [count_eq h]

private theorem shift_signed {x : Word} {n : Nat} (h : Nat.blt n 64 = true) :
    x.sshiftRight n = Binary.rightSigned.apply x (BitVec.ofNat 64 n) := by
  change _ = x.sshiftRight ((BitVec.ofNat 64 n).toNat % 64)
  rw [count_eq h]

private theorem high_eq (x y : Word) :
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 = Binary.high.apply x y := by
  apply BitVec.eq_of_toNat_eq
  change _ = (BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64)).toNat
  have lx := x.isLt
  have ly := y.isLt
  have small : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' lx ly
      _ = 2 ^ 128 := by norm_num
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.zeroExtend, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
    Nat.mod_eq_of_lt small]

private theorem count {n : Nat} (lt : n < 32) : ∃ k : Word, n = k.toNat ∧ 32 + n = (32 + k).toNat ∧
    k < 32 := by
  have eq : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨BitVec.ofNat 64 n, eq.symm, ?_, ?_⟩
  · rw [BitVec.toNat_add, eq]
    change _ = (32 + n) % 2 ^ 64
    omega
  · rw [BitVec.lt_def, eq]
    exact lt

private theorem word_left {x : Word} {n : Nat} (lt : n < 32) :
    ((x.truncate 32) <<< n).signExtend 64 = (x <<< (32 + n)).sshiftRight 32 := by
  obtain ⟨k, one, two, small⟩ := count lt
  rw [two, one, ← BitVec.shiftLeft_eq', ← BitVec.shiftLeft_eq']
  bv_decide

private theorem word_right {x : Word} {n : Nat} (pos : 0 < n) (lt : n < 32) :
    ((x.truncate 32) >>> n).signExtend 64 = (x <<< 32) >>> (32 + n) := by
  obtain ⟨k, one, two, small⟩ := count lt
  have big : 0 < k := by
    rw [BitVec.lt_def, ← one]
    exact pos
  rw [two, one, ← BitVec.ushiftRight_eq', ← BitVec.ushiftRight_eq']
  bv_decide

private theorem word_signed {x : Word} {n : Nat} (lt : n < 32) :
    ((x.truncate 32).sshiftRight n).signExtend 64 = (x <<< 32).sshiftRight (32 + n) := by
  obtain ⟨k, one, two, small⟩ := count lt
  rw [two, one, ← BitVec.sshiftRight_eq', ← BitVec.sshiftRight_eq']
  bv_decide

private theorem register_left (x y : Word) : ((x.truncate 32) <<< (y &&& 31).toNat).signExtend 64 =
    ((x <<< (y &&& 31).toNat) <<< 32).sshiftRight 32 := by
  rw [← BitVec.shiftLeft_eq', ← BitVec.shiftLeft_eq']
  bv_decide

private theorem register_right (x y : Word) :
    ((x.truncate 32) >>> (y &&& 31).toNat).signExtend 64 =
      ((((x <<< 32) >>> 32) >>> (y &&& 31).toNat) <<< 32).sshiftRight 32 := by
  rw [← BitVec.ushiftRight_eq', ← BitVec.ushiftRight_eq']
  bv_decide

private theorem register_signed (x y : Word) :
    ((x.truncate 32).sshiftRight (y &&& 31).toNat).signExtend 64 =
      ((x <<< 32).sshiftRight 32).sshiftRight (y &&& 31).toNat := by
  rw [← BitVec.sshiftRight_eq', ← BitVec.sshiftRight_eq']
  bv_decide

private theorem mulh_eq (x y : Word) :
    (((x.signExtend 128 * y.signExtend 128) >>> 64).truncate 64) = Binary.highSigned.apply x y := by
  have product : x.signExtend 128 * y.signExtend 128 = BitVec.ofInt 128 (x.toInt * y.toInt) :=
    (BitVec.ofInt_mul ..).symm
  apply BitVec.eq_of_toNat_eq
  change _ = (BitVec.ofInt 64 (x.toInt * y.toInt / 2 ^ 64)).toNat
  rw [product, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  generalize x.toInt * y.toInt = z
  push_cast
  omega

private theorem done {pc : Word} {r : Nat → Word} {m : Btcd.RiscV.Memory} {x y : Word}
    (eq : x = y) : State.mk pc (Btcd.RiscV.put r d x) m = ⟨pc, Btcd.RiscV.put r d y, m⟩ := by
  rw [eq]

/-- An instruction with a recipe writes its value. -/
theorem recipe_execute (h : recipe op = some (d, e)) : Allowed p u.regs op ∧
    execute op width u = ⟨u.pc + BitVec.ofNat 64 width,
      Btcd.RiscV.put u.regs d (e.value (Btcd.RiscV.reg u.regs)), u.mem⟩ := by
  have num (x : Word) (o : Binary) (v : Word) :
      o.apply x v = o.apply x (BitVec.ofNat 64 v.toNat) := by rw [num_eq]
  cases op <;> unfold recipe at h <;> try contradiction
  case addi => cases h; exact ⟨trivial, done (num _ .add _)⟩
  case addiw d a v =>
    cases h
    refine ⟨trivial, done ?_⟩
    rw [← low_value]
    exact congrArg (fun x : Word => (x.truncate 32).signExtend 64) (num _ .add _)
  case addw => cases h; exact ⟨trivial, done (low_value (.op .add (.reg _) (.reg _)) _)⟩
  case subw => cases h; exact ⟨trivial, done (low_value (.op .sub (.reg _) (.reg _)) _)⟩
  case mulw => cases h; exact ⟨trivial, done (low_value (.op .mul (.reg _) (.reg _)) _)⟩
  case sub => cases h; exact ⟨trivial, rfl⟩
  case mul => cases h; exact ⟨trivial, rfl⟩
  case mulhu => cases h; exact ⟨trivial, done (high_eq _ _)⟩
  case lui => cases h; exact ⟨trivial, done (num_eq _).symm⟩
  case add => cases h; exact ⟨trivial, rfl⟩
  case andi => cases h; exact ⟨trivial, done (num _ .and _)⟩
  case xori => cases h; exact ⟨trivial, done (num _ .xor _)⟩
  case ori => cases h; exact ⟨trivial, done (num _ .or _)⟩
  case sltiu => cases h; exact ⟨trivial, done ((less_eq _ _).trans (num _ .less _))⟩
  case slt => cases h; exact ⟨trivial, done (bit_ite _)⟩
  case sltu => cases h; exact ⟨trivial, done (less_eq _ _)⟩
  case band => cases h; exact ⟨trivial, rfl⟩
  case bor => cases h; exact ⟨trivial, rfl⟩
  case bxor => cases h; exact ⟨trivial, rfl⟩
  case sll => cases h; exact ⟨trivial, done (congrArg (_ <<< ·) (six _))⟩
  case srl => cases h; exact ⟨trivial, done (congrArg (_ >>> ·) (six _))⟩
  case sra => cases h; exact ⟨trivial, done (congrArg (BitVec.sshiftRight _) (six _))⟩
  case slli =>
    dsimp only at h
    split at h
    · cases h; exact ⟨trivial, done (shift_left ‹_›)⟩
    · contradiction
  case srli =>
    dsimp only at h
    split at h
    · cases h; exact ⟨trivial, done (shift_right ‹_›)⟩
    · contradiction
  case srai =>
    dsimp only at h
    split at h
    · cases h; exact ⟨trivial, done (shift_signed ‹_›)⟩
    · contradiction
  case slliw =>
    dsimp only at h
    split at h
    · rename_i lt
      have lt := Nat.blt_eq.mp lt
      cases h
      refine ⟨trivial, done ((word_left lt).trans ?_)⟩
      rw [shift_left (Nat.blt_eq.mpr (by omega))]
      rfl
    · contradiction
  case srliw =>
    dsimp only at h
    split at h
    · rename_i lt
      rw [Bool.and_eq_true] at lt
      have pos := Nat.blt_eq.mp lt.2
      have lt := Nat.blt_eq.mp lt.1
      cases h
      refine ⟨trivial, done ((word_right pos lt).trans ?_)⟩
      rw [shift_right (Nat.blt_eq.mpr (by omega))]
      rfl
    · contradiction
  case sraiw =>
    dsimp only at h
    split at h
    · rename_i lt
      have lt := Nat.blt_eq.mp lt
      cases h
      refine ⟨trivial, done ((word_signed lt).trans ?_)⟩
      rw [shift_signed (Nat.blt_eq.mpr (by omega))]
      rfl
    · contradiction
  case sllw =>
    cases h
    exact ⟨trivial, done ((register_left _ _).trans (by rw [← (five _).1]; rfl))⟩
  case sraw =>
    cases h
    exact ⟨trivial, done ((register_signed _ _).trans (by rw [← (five _).1]; rfl))⟩

/-- An added instruction with a recipe writes its value. -/
theorem recipeExtra_execute {op : Wide.Extra} (h : recipeExtra op = some (d, e)) :
    Wide.Allowed p u.regs op ∧ Wide.execute op width u = ⟨u.pc + BitVec.ofNat 64 width,
      Btcd.RiscV.put u.regs d (e.value (Btcd.RiscV.reg u.regs)), u.mem⟩ := by
  cases op <;> unfold recipeExtra at h <;> try contradiction
  case mulh => cases h; exact ⟨trivial, done (mulh_eq _ _)⟩
  case slti d a v =>
    cases h
    refine ⟨trivial, done ((bit_ite _).trans ?_)⟩
    change _ = bit (decide (_ < (BitVec.ofNat 64 v.toNat).toInt))
    rw [num_eq]
    rfl
  case sllw =>
    cases h
    exact ⟨trivial, done ((register_left _ _).trans (by rw [← (five _).1]; rfl))⟩
  case srlw =>
    cases h
    exact ⟨trivial, done ((register_right _ _).trans (by rw [← (five _).1]; rfl))⟩
  case sraw =>
    cases h
    exact ⟨trivial, done ((register_signed _ _).trans (by rw [← (five _).1]; rfl))⟩

private theorem yes {b c : Bool} {x y : Word} (same : b = c) :
    (if b then x else y) = if (bit c == 0) = true then y else x := by
  subst same
  cases b <;> rfl

private theorem no {b c : Bool} {x y : Word} (same : b = !c) :
    (if b then x else y) = if (bit c == 0) = false then y else x := by
  subst same
  cases c <;> rfl

/-- A branch goes to its target if the value of the condition is as described. -/
theorem branch_execute {c : Recipe} {sense : Bool} (h : branch op = some (c, sense, v)) :
    Allowed p u.regs op ∧ execute op width u =
      ⟨if (c.value (Btcd.RiscV.reg u.regs) == 0) = sense then u.pc + BitVec.ofNat 64 width
        else u.pc + v, u.regs, u.mem⟩ := by
  have less (x y : Word) : decide (x.toNat < y.toNat) = Nat.blt x.toNat y.toNat := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
  have geUnsigned (x y : Word) : decide (y.toNat ≤ x.toNat) = !Nat.blt x.toNat y.toNat := by
    rw [← less, ← decide_not, decide_eq_decide, Nat.not_lt]
  have geSigned (x y : Word) : decide (y.toInt ≤ x.toInt) = !decide (x.toInt < y.toInt) := by
    rw [← decide_not, decide_eq_decide, Int.not_lt]
  cases op <;> cases h <;> refine ⟨trivial, congrArg (State.mk · u.regs u.mem) ?_⟩
  case beq => exact yes rfl
  case bne => exact no rfl
  case bltu => exact yes (less _ _)
  case blt => exact yes rfl
  case bge => exact no (geSigned _ _)
  case bgeu => exact no (geUnsigned _ _)

end BtcLean.Impl.ISA.RV64.Tape
