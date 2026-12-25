import BtcLean.Impl.ISA.X86.BlockParseRun
import BtcLean.Impl.ISA.X86.KeyPathOpen

/-!
  # verifyWitnessProgram parses the control block on x86-64

  With two or more items left, the spend is a script path. The last item is the
  control block. The function passes it to parseControlBlockFields.

  Checked claims:
  * With `k` items left and `2 ≤ k`, every run calls parseControlBlockFields
    with item `k - 1`.
  * The frame then holds the number of items and the arguments of the function.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (ReadyIn block zeroAdd addZero)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify verifyArea InVerify)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm wit cap link : Word} {depth cost k : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The words that the function saved at its entry. -/
abbrev entered (link vm wit cap : Word) : Fields :=
  [(384, 8, link), (392, 8, vm), (400, 8, wit), (416, 8, cap)]

/-- With the number of items and three times this number. -/
abbrev counted (link vm wit cap : Word) (k : Nat) : Fields :=
  (200, 8, 3 * word k) :: (208, 8, word k) :: entered link vm wit cap

/-- The compiled address of a field in the header of item `k - 1`. -/
theorem row_last (some_ : 0 < k) (x y : Word) (back : x = -24 + y) :
    (3 * word k) <<< 3 + x = word (24 * (k - 1)) + y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' some_
  subst back
  rw [Nat.add_sub_cancel, word, word, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 j = z
  bv_decide

/-- The compiled form of three times a number. -/
theorem three_times (x : Word) : x + x <<< 1 = 3 * x := by bv_decide

/-- The function passes the last item to the parser of control blocks. -/
theorem parseCall (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 2757) sp g)
      (entered link vm wit cap) cost s)
    (args : s.regs 1 = word k ∧ s.regs 13 = wit) (many : 2 ≤ k ∧ k < 2 ^ 60)
    (row : Span (fun x => p.readable x ∧ I x) (lastRow wit k) 24) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Calls block (verify + 2821) sp g)
        (counted link vm wit cap k) cost u ∧ u.regs 0 = readLE start (lastRow wit k) 8 ∧
        u.regs 3 = readLE start (lastRow wit k + 8) 8 ∧
        u.regs 1 = readLE start (lastRow wit k + 16) 8 := by
  obtain ⟨a1, a13⟩ := args
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have value : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have pos : 0 < k := by omega
  have less : (0 + (word k + (0 + -1))).toNat = k - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, value,
      show (0 + -1 : Word).toNat = 2 ^ 64 - 1 by decide, show (0 : Word).toNat = 0 by decide]
    omega
  x86_block text
  simp only [a1]
  rw [ite_eq_right (by
    intro same
    have := congrArg BitVec.toNat (beq_iff_eq.mp same)
    rw [value] at this
    change k = 1 at this
    omega)]
  x86_block text
  simp only [a1]
  rw [ite_eq_right (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
    refine ⟨by rw [less, value]; omega, fun same => ?_⟩
    have := congrArg BitVec.toNat same
    rw [less, value] at this
    omega)]
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  refine Taproot.put user h.locals code 208 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero, run.stack, a1]
  refine Taproot.put user seat code 200 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans (three_times _)) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a13]
  simp only [three_times, row_last pos _ 0 (by decide : (-24 : Word) = -24 + 0),
    row_last pos _ 8 (by decide : (-16 : Word) = -24 + 8),
    row_last pos _ 16 (by decide : (-8 : Word) = -24 + 16), ← BitVec.add_assoc, addZero]
  have cell (off : Nat) (fits : off + 8 ≤ 24) :=
    user.read ((row.field off 8 fits).mono fun _ h => h.1)
  have old (off : Nat) (fits : off + 8 ≤ 24) :
      readLE m1 (lastRow wit k + BitVec.ofNat 64 off) 8 =
        readLE start (lastRow wit k + BitVec.ofNat 64 off) 8 :=
    seat.frame.read ((row.field off 8 fits).mono fun _ h => h.2)
  have cell0 := cell 0 (by decide)
  have old0 := old 0 (by decide)
  rw [show lastRow wit k + BitVec.ofNat 64 0 = lastRow wit k from BitVec.add_zero _] at cell0 old0
  exact ⟨cell0, cell 8 (by decide), cell 16 (by decide), Taproot.below user seat.frame deep,
    by dsimp only; decide, _, .refl,
    ⟨.of (m := m1) ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩ (by decide), by exact seat.called deep⟩,
    old0, old 8 (by decide), old 16 (by decide)⟩

end BtcLean.Impl.ISA.X86.WitnessTree
