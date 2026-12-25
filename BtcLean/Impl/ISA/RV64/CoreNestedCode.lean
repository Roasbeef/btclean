import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.RV64.CoreNestedPieces
import BtcLean.Impl.ISA.RV64.CorePushEnter
import BtcLean.Impl.ISA.RV64.CoreScriptHashEndCode

/-!
  # The code that pushes the redeem script on RV64

  If the redeem script is a witness program, VerifyScript copies it into a
  byte vector and pushes the vector to a new script.

  Checked claims:
  * The new script starts empty.
  * operator new is asked for as many bytes as the redeem script has.
  * All bytes are copied, and the push gets the vector and the new script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {x y z dst new : Word} {l i : Nat}

/-- The registers that the nested branch keeps. S9 is not one of them. -/
def VerifyCall.nested (R : VerifyCall) (x y z : Word) : List (Nat × Word) :=
  R.held ++ [(9, R.flags), (26, R.sp + 56#64), (21, 1), (23, x), (22, y), (27, z)]

/-- They are among those after the redeem script. -/
theorem triedNested (h : Regs (R.tried x y z) r) : Regs (R.nested x y z) r := by
  intro v mem
  refine h v ?_
  simp only [VerifyCall.nested, VerifyCall.tried, List.mem_append, List.mem_cons] at mem ⊢
  tauto

/-- The registers one by one. -/
theorem nestedRegs (h : Regs (R.nested x y z) r) : r 2 = R.sp ∧ r 3 = R.g 3 ∧ r 4 = R.g 4 ∧
    r 24 = R.cell ∧ r 8 = R.err ∧ r 18 = R.witness ∧ r 19 = R.sig ∧ r 20 = R.checker ∧
    r 9 = R.flags ∧ r 26 = R.sp + 56#64 ∧ r 21 = 1 ∧ r 23 = x ∧ r 22 = y ∧ r 27 = z := by
  simpa [Regs, VerifyCall.nested, VerifyCall.held, VerifyCall.live] using h

/-- Every callee keeps them. -/
theorem nestedOwn : ∀ v ∈ R.nested x y z, v.1 ∈ CoreSha.saved ∨ v = (2, R.sp) := by
  simp [VerifyCall.nested, VerifyCall.held, VerifyCall.live, CoreSha.saved]

/-- Show that a step keeps these registers. -/
macro (name := nestedKept) "nested_kept" : tactic => `(tactic| simp [VerifyCall.nested,
  VerifyCall.held, VerifyCall.live, put_apply])

/-- The variables around the copy. -/
def spanCells (dst : Word) (l : Nat) : List (Word × Nat × Word) :=
  [(8#64, 8, dst + word l), (16#64, 8, word l), (24#64, 8, word l)]

/-- The bounds of the redeem script are known, and the new script is empty. -/
private theorem nestedBounds (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (value : r 10 = 1) (small : l ≤ 520)
    (size : readLE m (R.sp + 180#64) 4 = heldSize l) (place : readLE m (R.sp + 8#64) 8 =
      R.sp + 152#64) (short : l ≤ 28 → dst = R.sp + 152#64)
    (block : ¬l ≤ 28 → readLE m (R.sp + 152#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 1654, r, m⟩ fun t =>
      t.pc = verifyEntry + 1682 ∧ Regs (R.nested x y z) t.regs ∧ t.regs 25 = dst ∧
      Changes (spots R.sp [(184#64, 32), (8#64, 8)]) m t.mem ∧
      Cells t.mem R.sp [(208#64, 8, 0), (8#64, 8, dst + word l)] := by
  have r2 := (triedRegs hold).1
  have value : r 10 = 1#64 := value
  have hold := triedNested hold
  refine enterNested 0 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, size, heldSigned small, value,
    show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rv_steps 5 code ex room [r2, (sizeTests small).1]
  by_cases le : l ≤ 28
  · obtain rfl := short le
    have same : heldSize l = word l := ite_eq_left le
    simp only [le, decide_true, ↓reduceIte]
    rv_steps 2 code ex room [r2, place, same, shifts (n := l) (by omega)] 28
    rw [BitVec.add_comm (word l)]
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by nested_kept), rfl, by rv_spots, by
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      rv_norm [and_self]⟩
  · have block := block le
    have same : heldSize l = word (l + 29) := ite_eq_right le
    simp only [le, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, block, same, X86.Counts.unbias,
      X86.Counts.signed (n := l) (by omega)] 28
    rw [BitVec.add_comm (word l)]
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by nested_kept), rfl, by rv_spots, by
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      rv_norm [and_self]⟩

/-- operator new is asked for the bytes. -/
private theorem nestedAsk (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (from_ : r 25 = dst) (small : l ≤ 520) (pos : 0 < l)
    (last : readLE m (R.sp + 8#64) 8 = dst + word l) :
    CheckedArrives p ⟨verifyEntry + 1682, r, m⟩ fun t =>
      t.pc = (HeapService.new).base ∧ t.regs 1 = verifyEntry + 1718 ∧
      Regs (R.nested x y z) t.regs ∧ t.regs 25 = dst ∧ t.regs 10 = word l ∧
      Changes (spots R.sp [(128#64, 24), (16#64, 16)]) m t.mem ∧
      Cells t.mem R.sp (spanCells dst l) := by
  have r2 := (nestedRegs hold).1
  have some : (word l == 0#64) = false := by
    simpa using X86.Counts.differ 0#64 pos (by omega)
  have plus : decide ((word l).toInt < (0#64 : Word).toInt) = false := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [X86.Counts.value (by omega)]; omega)]
    exact decide_eq_false (by rw [show (0#64 : Word).toInt = 0 from rfl]; omega)
  refine enterNested 28 linked (by decide) fun code ex => ?_
  rv_steps 5 code ex room [r2, from_, last, X86.Counts.distance,
    X86.Counts.signed (n := l) (by omega)]
  rv_steps 1 code ex room [r2]
  rw [plus, ite_eq_right Bool.false_ne_true]
  rv_steps 2 code ex room [r2, some, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only [HeapService.base]; decide, rfl,
    keepRegs hold (by nested_kept), from_, rfl, by rv_spots, by
      simp only [Cells, spanCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true]
      rv_norm [last, and_self]⟩

/-- The redeem script is a witness program. The new script is empty, and
operator new is asked for the bytes. -/
theorem nestedStart (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (value : r 10 = 1) (small : l ≤ 520) (pos : 0 < l)
    (size : readLE m (R.sp + 180#64) 4 = heldSize l) (place : readLE m (R.sp + 8#64) 8 =
      R.sp + 152#64) (short : l ≤ 28 → dst = R.sp + 152#64)
    (block : ¬l ≤ 28 → readLE m (R.sp + 152#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 1654, r, m⟩ fun t =>
      t.pc = (HeapService.new).base ∧ t.regs 1 = verifyEntry + 1718 ∧
      Regs (R.nested x y z) t.regs ∧ t.regs 25 = dst ∧ t.regs 10 = word l ∧
      Changes (spots R.sp [(184#64, 32), (128#64, 24), (8#64, 24)]) m t.mem ∧
      Cells t.mem R.sp ((208#64, 8, 0) :: spanCells dst l) := by
  obtain ⟨u, path, pc, regs, from_, keep, cells⟩ := nestedBounds linked room hold value small size
    place short block
  have linked := linked.trace path
  obtain ⟨pcU, g, m1⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path2, pcT, link, regsT, from2, count, keep2, cells2⟩ := nestedAsk linked room regs
    from_ small pos (cells (8#64, 8, _) (by simp))
  refine ⟨t, path.trans path2, pcT, link, regsT, from2, count, ?_,
    List.forall_mem_cons.mpr ⟨?_, cells2⟩⟩
  · exact (StackBlock.spots_cover keep (by decide)).trans
      (StackBlock.spots_cover keep2 (by decide))
  · exact (cells.changes keep2 (spots_apart (by
      change ∀ o ∈ _, ∀ z ∈ [((208#64 : Word), 8), (8#64, 8)], _
      decide))) (208#64, 8, 0) (by simp)

/-- The block is there. The loop starts. -/
theorem nestedGranted (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (value : r 10 = new) (from_ : r 25 = dst) (small : l ≤ 520)
    (pos : 0 < l) (cells : Cells m R.sp (spanCells dst l)) :
    CheckedArrives p ⟨verifyEntry + 1718, r, m⟩ fun t =>
      t.pc = verifyEntry + 1738 ∧ Regs (R.nested x y z) t.regs ∧ t.regs 25 = dst ∧
      t.regs 15 = new ∧ t.regs 14 = new + word l ∧
      Changes (spots R.sp [(128#64, 8), (144#64, 8)]) m t.mem ∧
      Cells t.mem R.sp [(128#64, 8, new), (144#64, 8, new + word l)] := by
  have r2 := (nestedRegs hold).1
  simp only [Cells, spanCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells
  obtain ⟨c8, c16, c24⟩ := cells
  have some := X86.Counts.differ dst pos (show l < 2 ^ 64 by omega)
  refine enterNested 64 linked (by decide) fun code ex => ?_
  rv_steps 4 code ex room [r2, value, from_, c8, c16, c24, some, Bool.false_eq_true,
    ↓reduceIte] 84
  rw [BitVec.add_comm (word l) new]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by nested_kept), from_, rfl, rfl,
    by rv_spots, by
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      rv_norm [and_self]⟩

/-- One byte is copied. -/
private theorem copyByte (linked : Linked p m) (hold : Regs (R.nested x y z) r)
    (from_ : r 25 = dst + word i) (into : r 15 = new + word i) (stop : r 14 = new + word l)
    (small : l ≤ 520) (lt : i < l) (read : Span p.readable (dst + word i) 1)
    (write : Span p.writable (new + word i) 1) :
    CheckedArrives p ⟨verifyEntry + 1738, r, m⟩ fun t =>
      t.pc = (if i + 1 = l then verifyEntry + 1754 else verifyEntry + 1738) ∧
      Regs (R.nested x y z) t.regs ∧ t.regs 25 = dst + word (i + 1) ∧
      t.regs 15 = new + word (i + 1) ∧ t.regs 14 = new + word l ∧
      t.mem = storeLE 1 m (new + word i) (readLE m (dst + word i) 1) := by
  have r0 : DataAccess p.readable (dst + word i) 1 := ⟨Nat.mod_one _, read⟩
  have w0 : DataAccess p.writable (new + word i) 1 := ⟨Nat.mod_one _, write⟩
  have next (q : Word) : q + word i + 1#64 = q + word (i + 1) := by
    rw [BitVec.add_assoc, show (1#64 : Word) = word 1 from rfl, X86.Counts.add]
  have back : new + word (i + 1) + 18446744073709551615#64 = new + word i := by
    rw [← next, BitVec.add_assoc, show (1#64 : Word) + 18446744073709551615#64 = 0 by decide]
    exact BitVec.add_zero _
  have test : (new + word (i + 1) == new + word l) = decide (i + 1 = l) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro eq
      have := congrArg BitVec.toNat (add_left_cancel eq)
      rwa [X86.Counts.value (by omega), X86.Counts.value (by omega)] at this
    · rintro rfl
      rfl
  refine enterNested 84 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [from_, into, next, back]
  rv_steps 1 code ex linked [stop, bne, test]
  refine ⟨_, .refl, ?_, keepRegs hold (by nested_kept), rfl, rfl, stop, rfl⟩
  by_cases last : i + 1 = l <;> simp only [last, decide_true, decide_false, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> decide

/-- The byte loaded into a register is stored unchanged. -/
private theorem byteLow (heap : Memory) (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- The loop copies all bytes. -/
theorem nestedCopy (linked : Linked p m) (hold : Regs (R.nested x y z) r)
    (from_ : r 25 = dst) (into : r 15 = new) (stop : r 14 = new + word l) (pos : 0 < l)
    (small : l ≤ 520) (read : Span p.readable dst l) (write : Span p.writable new l)
    (apart : DisjointRead new l dst l) :
    CheckedArrives p ⟨verifyEntry + 1738, r, m⟩ fun t => t.pc = verifyEntry + 1754 ∧
      Regs (R.nested x y z) t.regs ∧ t.regs 15 = new + word l ∧ ByteCopy m t.mem new dst l l := by
  suffices ∀ i ≤ l, ∃ t, CheckedTrace p ⟨verifyEntry + 1738, r, m⟩ t ∧
      t.pc = (if i = l then verifyEntry + 1754 else verifyEntry + 1738) ∧
      Regs (R.nested x y z) t.regs ∧ ByteCopy m t.mem new dst l i ∧
      t.regs 25 = dst + word i ∧ t.regs 15 = new + word i ∧ t.regs 14 = new + word l by
    obtain ⟨t, path, pc, regs, copied, -, at_, -⟩ := this l le_rfl
    rw [ite_eq_left rfl] at pc
    exact ⟨t, path, pc, regs, at_, copied⟩
  intro i bound
  induction i with
  | zero =>
    refine ⟨_, .refl, ?_, hold, .start, by simpa [word] using from_, by simpa [word] using into,
      stop⟩
    rw [ite_eq_right (by omega)]
  | succ i ih =>
    obtain ⟨⟨c, g, heap⟩, path, pc, regs, copied, g25, g15, g14⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at pc
    dsimp only at *
    subst pc
    have own : ∀ r ∈ [(new, l)], Span p.writable r.1 r.2 := List.forall_mem_singleton.mpr write
    obtain ⟨t, step, pc', regs', t25, t15, t14, mem⟩ := copyByte
      (linked.changes copied.changes own) regs g25 g15 g14 small (by omega)
      (read.field i 1 (by omega)) (write.field i 1 (by omega))
    refine ⟨t, path.trans step, pc', regs', ?_, t25, t15, t14⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart _ (byteLow ..)

/-- The end of the vector is stored, and the push is asked for. -/
theorem nestedPush (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (stop : r 15 = new) :
    CheckedArrives p ⟨verifyEntry + 1754, r, m⟩ fun t =>
      t.pc = push ∧ t.regs 1 = verifyEntry + 1772 ∧ Regs (R.nested x y z) t.regs ∧
      t.regs 25 = R.sp + 128#64 ∧ t.regs 10 = R.sp + 184#64 ∧ t.regs 11 = R.sp + 128#64 ∧
      t.mem = storeLE 8 m (R.sp + 136#64) new := by
  have r2 := (nestedRegs hold).1
  refine enterNested 100 linked (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, stop]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by nested_kept), rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
