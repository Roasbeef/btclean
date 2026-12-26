import BtcLean.Impl.ISA.RV64.BlockParseRun
import BtcLean.Impl.ISA.RV64.KeyPathOpen

/-!
  # verifyWitnessProgram parses the control block on RV64

  With two or more items left, the spend is a script path. The last item is the
  control block. The function parses it and keeps the parts in its frame.

  Checked claims:
  * With `k` items left and `2 ≤ k`, every run calls parseControlBlockFields
    with item `k - 1`.
  * After a nil error the frame holds the parts of the control block.
  * Every other error is the result of the function.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn put block)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm wit cap link : Word} {depth cost k : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The words that the function saved at its entry. -/
abbrev entered (link vm wit cap : Word) : Fields :=
  [(0, 8, link), (392, 8, vm), (400, 8, wit), (416, 8, cap)]

/-- With the number of items and the size of their headers. -/
abbrev counted (link vm wit cap : Word) (k : Nat) : Fields :=
  (208, 8, 24 * word k) :: (216, 8, word k) :: entered link vm wit cap

/-- The compiled address of the header of item `k - 1`. -/
theorem row_last (some_ : 0 < k) : 24 * word k + -24 + wit = lastRow wit k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' some_
  rw [lastRow, Nat.add_sub_cancel, word, word, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.mul_add,
    BitVec.add_comm wit]
  generalize 24 * BitVec.ofNat 64 j = y
  rw [BitVec.add_assoc y]
  exact congrArg (· + wit) (BitVec.add_zero y)

/-- The function passes the last item to the parser of control blocks. -/
theorem parseCall (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2096) (entered link vm wit cap) cost s)
    (args : s.regs 5 = vm ∧ s.regs 12 = word k ∧ s.regs 22 = wit ∧ s.regs 7 = 24)
    (many : 2 ≤ k ∧ k < 2 ^ 60) (row : Span (fun x => p.readable x ∧ I x) (lastRow wit k) 24)
    (aligned : (lastRow wit k).toNat % 8 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first block (counted link vm wit cap k) cost u ∧
        u.regs 1 = verify + 2136 ∧ u.regs 10 = readLE start (lastRow wit k) 8 ∧
        u.regs 11 = readLE start (lastRow wit k + 8) 8 ∧
        u.regs 12 = readLE start (lastRow wit k + 16) 8 := by
  obtain ⟨-, a12, a22, a7⟩ := args
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have value : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have less : (word k + -1).toNat = k - 1 := by
    rw [BitVec.toNat_add, value, show (-1 : Word).toNat = 2 ^ 64 - 1 by decide]
    omega
  have cell (off : Nat) (fits : off + 8 ≤ 24) (even : off % 8 = 0) :
      DataAccess p.readable (lastRow wit k + word off) 8 := by
    refine ⟨?_, (row.field off 8 fits).mono fun _ h => h.1⟩
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have cell0 := cell 0 (by decide) (by decide)
  rw [show lastRow wit k + word 0 = lastRow wit k from BitVec.add_zero _] at cell0
  rv_window text ex
  simp only [a12]
  rw [ite_eq_right (by
    intro zero
    have := congrArg BitVec.toNat (beq_iff_eq.mp zero)
    rw [less] at this
    change k - 1 = 0 at this
    omega)]
  rv_window text ex
  simp only [a12]
  rw [ite_eq_right (by rw [decide_eq_true_eq, less, value]; omega)]
  rv_window text ex
  simp only [h.stack, a12]
  refine put h.locals code 216 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, a7, a12]
  refine put seat code 208 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have old (off : Nat) (fits : off + 8 ≤ 24) :
      readLE m1 (lastRow wit k + word off) 8 = readLE start (lastRow wit k + word off) 8 :=
    seat.frame.read ((row.field off 8 fits).mono fun _ h => h.2)
  have old0 := old 0 (by decide)
  rw [show lastRow wit k + word 0 = lastRow wit k from BitVec.add_zero _] at old0
  have at_ : 24#64 * word k + (-24#64 + wit) = lastRow wit k :=
    (BitVec.add_assoc _ _ _).symm.trans (row_last (by omega))
  have far (x : Word) : 24#64 * word k + (-24#64 + (wit + x)) = lastRow wit k + x := by
    rw [← at_, BitVec.add_assoc, BitVec.add_assoc]
  rv_window text ex
  simp only [a22, BitVec.ofNat_eq_ofNat, at_, far]
  refine ⟨cell0, cell 8 (by decide) (by decide), cell 16 (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide,
    old0, old 8 (by decide), old 16 (by decide)⟩

end BtcLean.Impl.ISA.RV64.WitnessTree
