import BtcLean.Impl.ISA.X86.MultisigBlame

/-!
  # The number tests of btcd's opcodeCheckMultiSig on x86-64

  PopInt returns the number of keys and the number of signatures. Go first
  clamps a number to 32 bits. The operands have at most four bytes, so this
  step never changes the number.

  Checked claims:
  * The opcode goes to the code of an error if the number of keys is negative or
    above 20, or if the script gets more than 201 operations.
  * It does the same if the number of signatures is negative or above the number
    of keys.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp g vm link : Word}
  {depth cost ops k : Nat} {start first : Memory} {l : Segwit.Fields} {rs : List (Word × Nat)}
  {s : State} {n : Int}

/-- A small number as a signed word. -/
theorem int_word (small : n.natAbs < 2 ^ 31) : (BitVec.ofInt 64 n).toInt = n := by
  rw [BitVec.toInt_ofInt, Int.bmod]
  omega

/-- The low half of a small number gives the number again. -/
theorem int_sign (small : n.natAbs < 2 ^ 31) :
    ((BitVec.ofInt 64 n).truncate 32).signExtend 64 = BitVec.ofInt 64 n := by
  have low : ((BitVec.ofInt 64 n).truncate 32).toInt = n := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toInt_setWidth, BitVec.toNat_ofInt, Int.bmod]
    omega
  rw [BitVec.signExtend, low]

/-- The opcode refuses a number of keys that is negative or above 20. -/
theorem keysRange (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (run : Runs (here + word 71) sp g s) (t0 : s.regs 0 = BitVec.ofInt 64 n) (t3 : s.regs 3 = 0)
    (small : n.natAbs < 2 ^ 31) (bad : n < 0 ∨ 20 < n) :
    CheckedArrives p s fun u => (∃ f ∈ faults, Runs (here + word f.1) sp g u) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have int := int_word small
  refine from_pc run.pc ?_
  go_step text run [t0, t3]
  rw [ite_eq_right (by decide)]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [int]
    exact decide_eq_true (by change n ≤ 2147483647; omega))]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [int]
    exact decide_eq_true (by change (-2147483648 : Int) ≤ n; omega))]
  go_step text run [t0, int_sign small]
  by_cases neg : n < 0
  · rw [ite_eq_left (by rw [int]; simpa using neg)]
    exact ⟨by dsimp only; decide, _, .refl, ⟨_, .tail _ (.tail _ (.head _)),
      ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩⟩, rfl⟩
  rw [ite_eq_right (by rw [int]; simpa using neg)]
  go_step text run []
  rw [ite_eq_left (by
    rw [int]
    simpa using (show (20 : Int) < n by omega))]
  exact ⟨by dsimp only; decide, _, .refl, ⟨_, .tail _ (.head _),
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩⟩, rfl⟩

/-- The opcode admits a number of keys up to 20. -/
theorem keysAdmit (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (run : Runs (here + word 71) sp g s) (t0 : s.regs 0 = word k) (t3 : s.regs 3 = 0)
    (few : k ≤ 20) :
    CheckedArrives p s fun u => (Runs (here + word 138) sp g u ∧ u.regs 1 = word k) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have int : (word k).toInt = k := word_signed (by omega)
  have cut : ((word k).truncate 32).signExtend 64 = word k := sign_word (by omega)
  refine from_pc run.pc ?_
  go_step text run [t0, t3]
  rw [ite_eq_right (by decide)]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [int]
    exact decide_eq_true (by change (k : Int) ≤ 2147483647; omega))]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [int]
    exact decide_eq_true (by change (-2147483648 : Int) ≤ k; omega))]
  go_step text run [t0, cut]
  rw [ite_eq_right (by rw [int]; simp)]
  go_step text run []
  rw [ite_eq_right (by
    rw [int]
    simpa using (show ¬(20 : Int) < k by omega))]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The opcode refuses keys that are too many for the number of operations. It
has already stored the new number. -/
theorem opsRange
    (b : Stage p H layout rs sp g depth I start first [(632, 8, vm), (592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I (vm + 376) 8 s.mem)
    (mine : (vm + 376, 8) ∈ rs) (count : readLE s.mem (vm + 376) 8 = word ops)
    (run : Runs (here + word 138) sp g s) (t1 : s.regs 1 = word k)
    (few : k ≤ 20) (small : ops ≤ 201) (many : 201 < ops + k) :
    CheckedArrives p s fun u => (∃ f ∈ faults, Runs (here + word f.1) sp g u) ∧
      Stage p H layout rs sp g depth I start first [(632, 8, vm), (592, 8, link)] cost u.mem := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have int {i : Nat} (small : i < 2 ^ 63) : (word i).toInt = i := word_signed small
  have sum : word ops + word k = word (ops + k) := by rw [word, word, word, BitVec.ofNat_add]
  refine from_pc run.pc ?_
  go_step text run [t1, known% h 632 8 vm, count, sum]
  refine ⟨h.get user 632 8 (by decide), user.read own.read, ?_⟩
  refine b.store user code own mine 0 8 (BitVec.add_zero _).symm le_rfl fun q _ b _ text => ?_
  go_step text run []
  rw [ite_eq_left (by
    rw [int (by omega)]
    simpa using (show (201 : Int) < (ops + k : Nat) by omega))]
  exact ⟨by dsimp only; decide, _, .refl, ⟨_, .head _,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩⟩, b⟩

/-- The opcode refuses a number of signatures that is negative or above the
number of keys. -/
theorem sigsRange (h : Kept p H layout sp g depth I start first [(216, 8, word k)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + word 965) sp g s)
    (t0 : s.regs 0 = BitVec.ofInt 64 n) (t3 : s.regs 3 = 0) (small : n.natAbs < 2 ^ 31)
    (few : k ≤ 20) (bad : n < 0 ∨ (k : Int) < n) :
    CheckedArrives p s fun u => (∃ f ∈ faults, Runs (here + word f.1) sp g u) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have int := int_word small
  have k_int : (word k).toInt = k := word_signed (by omega)
  refine from_pc run.pc ?_
  go_step text run [t0, t3]
  rw [ite_eq_right (by decide)]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [int]
    exact decide_eq_true (by change n ≤ 2147483647; omega))]
  go_step text run [t0, t3]
  rw [ite_eq_left (by
    rw [int]
    exact decide_eq_true (by change (-2147483648 : Int) ≤ n; omega))]
  go_step text run [t0, int_sign small]
  by_cases neg : n < 0
  · rw [ite_eq_left (by rw [int]; simpa using neg)]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
        ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩⟩, rfl⟩
  rw [ite_eq_right (by rw [int]; simpa using neg)]
  go_step text run [known% h 216 8 (word k)]
  refine ⟨h.get user 216 8 (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [int, k_int]
    simpa using (show (k : Int) < n by omega))]
  exact ⟨by dsimp only; decide, _, .refl, ⟨_, .tail _ (.tail _ (.tail _ (.head _))),
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Multisig
