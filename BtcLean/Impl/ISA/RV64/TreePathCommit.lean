import BtcLean.Impl.ISA.RV64.LeafCommitRun
import BtcLean.Impl.ISA.RV64.TreePathCopy

/-!
  # verifyWitnessProgram checks the leaf commitment on RV64

  The item before the control block is the script. The function saves its header
  and passes the parsed control block, the witness program and the script to
  verifyTaprootLeafCommitment.

  Checked claims:
  * With `k` items left and `2 ≤ k`, every run calls the commitment check with
    the script of item `k - 2`.
  * The frame then holds the header of the script and the number `k - 2`.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn put commit)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm wit cap link x : Word} {depth cost k : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {r : Nat → Word}

/-- The header of the script in the frame, and the number of items before it. -/
abbrev leafed (data len room : Word) (k : Nat) (l : Fields) : Fields :=
  (168, 8, room) :: (152, 8, len) :: (224, 8, data) :: (200, 8, word (k - 2)) :: l

/-- The compiled address of the header of item `k - 2`. -/
theorem row_script (two : 2 ≤ k) : 24 * word k + (-48 + wit) = lastRow wit (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' two
  rw [lastRow, show j + 2 - 1 - 1 = j by omega, word, word, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.mul_add, BitVec.add_comm wit]
  generalize 24 * BitVec.ofNat 64 j = y
  rw [← BitVec.add_assoc, BitVec.add_assoc y]
  exact congrArg (· + wit) (BitVec.add_zero y)

/-- The function passes the script to the commitment check. -/
theorem commitCall (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2222)
      (parts r x (counted link vm wit cap k)) cost s)
    (many : 2 ≤ k ∧ k < 2 ^ 60)
    (engine : Span (fun x => p.readable x ∧ I x) vm 440) (even : vm.toNat % 8 = 0)
    (row : Span (fun x => p.readable x ∧ I x) (lastRow wit (k - 1)) 24)
    (aligned : (lastRow wit (k - 1)).toNat % 8 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first commit
        (leafed (readLE start (lastRow wit (k - 1)) 8) (readLE start (lastRow wit (k - 1) + 8) 8)
          (readLE start (lastRow wit (k - 1) + 16) 8) k
          (parts r x (counted link vm wit cap k))) cost u ∧
        u.regs 1 = verify + 2280 ∧ u.regs 10 = s.regs 10 ∧
        u.regs 11 = readLE start (vm + 392) 8 ∧ u.regs 12 = readLE start (vm + 400) 8 ∧
        u.regs 13 = readLE start (vm + 408) 8 ∧ u.regs 14 = readLE start (lastRow wit (k - 1)) 8 ∧
        u.regs 15 = readLE start (lastRow wit (k - 1) + 8) 8 ∧
        u.regs 16 = readLE start (lastRow wit (k - 1) + 16) 8 := by
  have value : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have two : word k + -2 = word (k - 2) := by
    rw [show k = k - 2 + 2 by omega, word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have less : (word (k - 2)).toNat = k - 2 := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have cell {b : Word} {n : Nat} (row : Span (fun x => p.readable x ∧ I x) b n)
      (aligned : b.toNat % 8 = 0) (off : Nat) (fits : off + 8 ≤ n) (even : off % 8 = 0) :
      DataAccess p.readable (b + word off) 8 := by
    refine ⟨?_, (row.field off 8 fits).mono fun _ h => h.1⟩
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have cell0 := cell row aligned 0 (by decide) (by decide)
  rw [show lastRow wit (k - 1) + word 0 = lastRow wit (k - 1) from BitVec.add_zero _] at cell0
  have old {m : Memory} (f : GoFrame p H ⟨sp, depth, 424⟩ g I start m) {b : Word} {n : Nat}
      (row : Span (fun x => p.readable x ∧ I x) b n) (off : Nat) (fits : off + 8 ≤ n) :
      readLE m (b + word off) 8 = readLE start (b + word off) 8 :=
    f.read ((row.field off 8 fits).mono fun _ h => h.2)
  have old0 {m : Memory} (f : GoFrame p H ⟨sp, depth, 424⟩ g I start m) :
      readLE m (lastRow wit (k - 1)) 8 = readLE start (lastRow wit (k - 1)) 8 :=
by
    have := old f row 0 (by decide)
    rwa [show lastRow wit (k - 1) + word 0 = lastRow wit (k - 1) from BitVec.add_zero _] at this
  have at_ := row_script (wit := wit) many.1
  have w216 : readLE s.mem (sp + 216) 8 = word k := h.know (216, 8, word k) (by simp)
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine ⟨h.get (q := word 216) (of_decide_eq_true rfl), ?_⟩
  rw [w216, two, ite_eq_right (by rw [decide_eq_true_eq, less, value]; omega)]
  rv_window text ex
  simp only [h.stack]
  refine put h.locals code 200 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have w208 : readLE m0 (sp + 208) 8 = 24 * word k := seat.holds (208, 8, 24 * word k) (by simp)
  have w400 : readLE m0 (sp + 400) 8 = wit := seat.holds (400, 8, wit) (by simp)
  rv_window text ex
  simp only [h.stack, w208, w400, at_, old0 seat.frame]
  refine ⟨seat.frame.get (o := word 208) (of_decide_eq_true rfl),
    seat.frame.get (o := word 400) (of_decide_eq_true rfl), cell0, ?_⟩
  refine put seat code 224 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  rw [show readLE m1 (lastRow wit (k - 1) + 8) 8 = _ from old seat.frame row 8 (by decide)]
  refine ⟨cell row aligned 8 (by decide) (by decide), ?_⟩
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  rw [show readLE m2 (lastRow wit (k - 1) + 16) 8 = _ from old seat.frame row 16 (by decide)]
  refine ⟨cell row aligned 16 (by decide) (by decide), ?_⟩
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  have w392 : readLE m3 (sp + 392) 8 = vm := seat.holds (392, 8, vm) (by simp)
  rv_window text ex
  simp only [h.stack, w392]
  refine ⟨seat.frame.get (o := word 392) (of_decide_eq_true rfl),
    cell engine even 392 (by decide) (by decide), cell engine even 400 (by decide) (by decide),
    cell engine even 408 (by decide) (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide, rfl,
    old seat.frame engine 392 (by decide), old seat.frame engine 400 (by decide),
    old seat.frame engine 408 (by decide), rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessTree
