import BtcLean.Impl.ISA.X86.LeafCommitRun
import BtcLean.Impl.ISA.X86.TreePathCopy

/-!
  # verifyWitnessProgram checks the leaf commitment on x86-64

  The item before the control block is the script. The function saves its header
  and passes the parsed control block, the witness program and the script to
  verifyTaprootLeafCommitmentFields.

  Checked claims:
  * With `k` items left and `2 ≤ k`, every run calls the commitment check with
    the script of item `k - 2`.
  * The frame then holds the header of the script and the number `k - 2`.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (lastRow)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (ReadyIn commit view zeroAdd)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify verifyArea InVerify)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm wit cap link x : Word} {depth cost k : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {r : Nat → Word}

/-- The header of the script in the frame, and the number of items before it. -/
abbrev leafed (data len room : Word) (k : Nat) (l : Fields) : Fields :=
  (160, 8, room) :: (144, 8, len) :: (216, 8, data) :: (192, 8, word (k - 2)) :: l

/-- The compiled address of a field in the header of item `k - 2`. -/
theorem row_script (two : 2 ≤ k) (x y : Word) (back : x = -48 + y) :
    (3 * word k) <<< 3 + x = word (24 * (k - 1 - 1)) + y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' two
  subst back
  rw [show j + 2 - 1 - 1 = j by omega, word, word, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 j = z
  bv_decide

set_option maxHeartbeats 400000 in
-- The block has five stores and eleven loads.
/-- The function passes the script to the commitment check. -/
theorem commitCall (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 2957) sp g)
      (parts r x (counted link vm wit cap k)) cost s) (many : 2 ≤ k ∧ k < 2 ^ 60)
    (engine : Span (fun x => p.readable x ∧ I x) vm 440)
    (row : Span (fun x => p.readable x ∧ I x) (lastRow wit (k - 1)) 24) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Calls commit (verify + 3082) sp g)
        (leafed (readLE start (lastRow wit (k - 1)) 8) (readLE start (lastRow wit (k - 1) + 8) 8)
          (readLE start (lastRow wit (k - 1) + 16) 8) k
          (parts r x (counted link vm wit cap k))) cost u ∧ u.regs 0 = s.regs 0 ∧
        u.regs 3 = readLE start (vm + 392) 8 ∧ u.regs 1 = readLE start (vm + 400) 8 ∧
        u.regs 7 = readLE start (vm + 408) 8 ∧ u.regs 6 = readLE start (lastRow wit (k - 1)) 8 ∧
        u.regs 8 = readLE start (lastRow wit (k - 1) + 8) 8 ∧
        u.regs 9 = readLE start (lastRow wit (k - 1) + 16) 8 := by
  have value : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have two : word k + -2 = word (k - 2) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' many.1
    rw [Nat.add_sub_cancel, word, word, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 j = z
    bv_decide
  have less : (word (k - 2)).toNat = k - 2 := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have old {m : Memory} (f : GoFrame p H ⟨sp, depth, 424⟩ g I start m) {b : Word} {n : Nat}
      (row : Span (fun x => p.readable x ∧ I x) b n) (off : Nat) (fits : off + 8 ≤ n) :
      UserSpan p.readable (b + word off) 8 ∧
        readLE m (b + word off) 8 = readLE start (b + word off) 8 :=
    ⟨user.read ((row.field off 8 fits).mono fun _ h => h.1),
      f.read ((row.field off 8 fits).mono fun _ h => h.2)⟩
  have old0 {m : Memory} (f : GoFrame p H ⟨sp, depth, 424⟩ g I start m) :
      UserSpan p.readable (lastRow wit (k - 1)) 8 ∧
        readLE m (lastRow wit (k - 1)) 8 = readLE start (lastRow wit (k - 1)) 8 := by
    have := old f row 0 (by decide)
    rwa [show lastRow wit (k - 1) + word 0 = lastRow wit (k - 1) from BitVec.add_zero _] at this
  have w208 : readLE s.mem (sp + 208) 8 = word k := h.know (208, 8, word k) (by simp)
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack, w208, two]
  refine ⟨h.get user (q := 208) (k := 8) (by decide), ?_⟩
  rw [ite_eq_right (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
    refine ⟨by rw [less, value]; omega, fun same => ?_⟩
    have := congrArg BitVec.toNat same
    rw [less, value] at this
    omega)]
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user h.locals code 192 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have w200 : readLE m0 (sp + 200) 8 = 3 * word k := seat.holds (200, 8, 3 * word k) (by simp)
  have w400 : readLE m0 (sp + 400) 8 = wit := seat.holds (400, 8, wit) (by simp)
  have at0 : wit + ((3 * word k) <<< 3 + -48) = lastRow wit (k - 1) := by
    rw [row_script many.1 (-48) 0 (by decide)]
    exact congrArg (wit + ·) (BitVec.add_zero _)
  have at8 : wit + ((3 * word k) <<< 3 + -40) = lastRow wit (k - 1) + 8 := by
    rw [row_script many.1 (-40) 8 (by decide), ← BitVec.add_assoc]
    rfl
  have at16 : wit + ((3 * word k) <<< 3 + -32) = lastRow wit (k - 1) + 16 := by
    rw [row_script many.1 (-32) 16 (by decide), ← BitVec.add_assoc]
    rfl
  x86_block text
  simp only [zeroAdd, run.stack, w200, w400, at0]
  rw [(old0 seat.frame).2]
  refine ⟨view user (o := 200) (n := 8) seat.frame (by dsimp only; decide),
    view user (o := 400) (n := 8) seat.frame (by dsimp only; decide), (old0 seat.frame).1, ?_⟩
  refine Taproot.put user seat code 216 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, at8]
  rw [show readLE m1 (lastRow wit (k - 1) + 8) 8 = _ from (old seat.frame row 8 (by decide)).2]
  refine ⟨(old seat.frame row 8 (by decide)).1, ?_⟩
  refine Taproot.put user seat code 144 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, at16]
  rw [show readLE m2 (lastRow wit (k - 1) + 16) 8 = _ from (old seat.frame row 16 (by decide)).2]
  refine ⟨(old seat.frame row 16 (by decide)).1, ?_⟩
  refine Taproot.put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  have w392 : readLE m3 (sp + 392) 8 = vm := seat.holds (392, 8, vm) (by simp)
  have e0 := old seat.frame engine 392 (by decide)
  have e1 := old seat.frame engine 400 (by decide)
  have e2 := old seat.frame engine 408 (by decide)
  x86_block text
  simp only [zeroAdd, run.stack, w392]
  exact ⟨view user (o := 392) (n := 8) seat.frame (by dsimp only; decide), e0.1, e1.1, e2.1,
    Taproot.below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m3) ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩ (by decide), by exact seat.called deep⟩,
    rfl, e0.2, e1.2, e2.2, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.WitnessTree
