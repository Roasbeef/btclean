import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.X86.CheckSigPushEnter
import BtcLean.Impl.ISA.X86.NestedPieces
import BtcLean.Impl.ISA.X86.ScriptHashVerdictCode

/-!
  # The bytes of a nested witness program on x86-64

  If the redeem script is a witness program, VerifyScript copies the redeem
  script into a vector. It then writes the push of these bytes into a new
  script in its frame.

  Checked claims:
  * The new script starts empty.
  * The bounds of the redeem script are known for a short and a long one.
  * operator new is asked for as many bytes as the redeem script has.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err obj dst flags out stop : Word} {l : Nat}
  {r : Nat → Word} {f : Flags}

/-- The registers that the nested branch keeps. -/
def NestedKept (r : Nat → Word) (t : State) : Prop :=
  ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], t.regs j = r j

/-- After success the witness flag is tested first. -/
theorem nestedFlag (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (flag : readLE m (sp + 32#64) 4 = witnessFlag flags)
    (on : witnessFlag flags ≠ 0) :
    CheckedArrives p ⟨verifyEntry + 2760, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2917 ∧ t.fsBase = fs ∧ NestedKept r t ∧ t.mem = m) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2760 = Piece.verdict.base + 88 by decide]
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (witnessFlag flags)))) = witnessFlag flags := by
    simp only [witnessFlag]
    bv_decide
  have test : (witnessFlag flags == 0#64) = false := by simpa using on
  x86_steps 1 linked ex room [frame, flag, low, test, Bool.not_false, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    by simp [NestedKept, put_apply], rfl⟩

/-- The redeem script is tested for a witness program. The version and the
program go into the frame. -/
theorem nestedTest (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 24#64) 8 = obj) :
    CheckedArrives p ⟨verifyEntry + 2917, r, f, m, fs⟩ (fun t =>
      Calling sp fs r (storeLE 8 m (sp + 16#64) (sp + 176#64)) programEntry (verifyEntry + 2953)
        t ∧ t.regs 7 = obj ∧ t.regs 6 = sp + 108#64 ∧ t.regs 2 = sp + 176#64) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2917 = Piece.verdict.base + 245 by decide]
  x86_steps 2 linked ex room [top, frame, cell]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
    rfl, rfl⟩

/-- The fill changes only its range. -/
private theorem fill_changes (m : Memory) (sp v : Word) :
    Changes (spots sp [(272#64, 32)]) m (repeatDword m (sp + 272#64) 8 v) := by
  intro x out
  refine ite_eq_right ?_
  exact outside_iff.mp out (sp + 272#64, 32) (by simp [spots])

/-- A word of zero bytes is zero. -/
private theorem read_zero (a : Word) : ∀ n, (∀ i < n, m (a + BitVec.ofNat 64 i) = 0) →
    readLE m a n = 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [readLE, read_zero a n fun i lt => h i (by omega), h n (by omega)]
    simp

/-- After the fill the object is an empty script. -/
private theorem fill_empty (m : Memory) (a : Word) :
    HeapScript (repeatDword m a 8 0) a a 0 [] := by
  refine ⟨.inl ⟨by simp, rfl, rfl, read_zero _ _ fun i lt => ?_⟩, rfl⟩
  have offset : (a + 28#64 + BitVec.ofNat 64 i - a).toNat = 28 + i := by
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat, Nat.reducePow]
    omega
  simp only [repeatDword, offset, show 28 + i < 4 * 8 by omega, ↓reduceIte]
  simp

/-- The redeem script is a witness program. The object for the push is
cleared. -/
theorem nestedClear (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (value : r 0 = 1#64) (df : (r dfSlot).getLsbD 0 = false)
    (small : l ≤ 520) (size : readLE m (sp + 268#64) 4 = heldSize l) :
    CheckedArrives p ⟨verifyEntry + 2953, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2996 ∧ t.fsBase = fs ∧ NestedKept r t ∧ t.regs 2 = heldSize l ∧
      Changes (spots sp [(0#64, 8), (272#64, 32)]) m t.mem ∧
      readLE t.mem sp 8 = sp + 272#64 ∧
      HeapScript t.mem (sp + 272#64) (sp + 272#64) 0 []) := by
  have full := linked
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 2953 = NestedPiece.nested.base + 0 by decide]
  x86_steps 1 linked ex room [frame, value, size,
    show BitVec.truncate 8 1#64 = 1#8 from rfl, oneResult, heldSize_low small,
    Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 linked ex room [frame, size,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 by decide] 41
  have store := room.store 272#64 32 (by decide)
  have seat := linked
  x86_block linked 43
  rw [ite_eq_left ⟨df, show (sp + 272#64).toNat + 4 * (8#64 : Word).toNat ≤ 2 ^ 64 from store.1⟩]
  refine ⟨store, ?_⟩
  have keep := fill_changes (storeLE 8 m sp (sp + 272#64)) sp 0#64
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    by simp [NestedKept, put_apply], rfl, ?_, ?_, fill_empty _ _⟩
  · have first : Changes (spots sp [(0#64, 8)]) m (storeLE 8 m sp (sp + 272#64)) := by
      spot_changes
    exact (first.mono (by simp [spots])).trans (keep.mono (by simp [spots]))
  · refine (keep.read (Clear.apart (r := (sp, 8)) ?_)).trans (by stack_reads)
    simpa [spots] using (show SlotsApart (272#64, 32) (0#64, 8) by decide).spots (sp := sp)

variable {a : Word}

/-- The bounds of a short redeem script. -/
private theorem boundsShort (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (count : r 2 = heldSize l) (le : l ≤ 28)
    (short : dst = sp + 240#64) (cell : readLE m (sp + 24#64) 8 = sp + 240#64) :
    CheckedArrives p ⟨verifyEntry + 2996, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3030 ∧ t.fsBase = fs ∧ NestedKept r t ∧
      Changes (spots sp [(24#64, 16)]) m t.mem ∧
      Cells t.mem sp [(24#64, 8, dst + word l), (32#64, 8, dst)]) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 2996 = NestedPiece.nested.base + 43 by decide]
  rw [heldSize, ite_eq_left le] at count
  x86_steps 1 linked ex room [frame, count, Counts.low (show l < 2 ^ 32 by omega),
    Counts.low28, Counts.value (show l < 2 ^ 64 by omega), Counts.inline
    (show l < 2 ^ 64 by omega), le, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 linked ex room [frame, count, cell]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    by simp [NestedKept, put_apply], ?_, ?_⟩
  · exact Changes.trans (StackBlock.spots_cover (os := [(32#64, 8), (24#64, 8)]) (by spot_changes)
      (by decide)) .refl
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    rw [short, BitVec.add_assoc]
    exact ⟨rfl, rfl⟩

/-- The bounds of a long redeem script. -/
private theorem boundsLong (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (count : r 2 = heldSize l) (long : ¬l ≤ 28) (small : l ≤ 520)
    (cell : readLE m (sp + 240#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 2996, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3030 ∧ t.fsBase = fs ∧ NestedKept r t ∧
      Changes (spots sp [(24#64, 16)]) m t.mem ∧
      Cells t.mem sp [(24#64, 8, dst + word l), (32#64, 8, dst)]) := by
  have whole := linked
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 2996 = NestedPiece.nested.base + 43 by decide]
  rw [heldSize, ite_eq_right long] at count
  x86_steps 1 linked ex room [frame, count, Counts.low (show l + 29 < 2 ^ 32 by omega),
    Counts.low28, Counts.value (show l + 29 < 2 ^ 64 by omega), Counts.inline
    (show l + 29 < 2 ^ 64 by omega), Counts.biased, Bool.not_false, ↓reduceIte]
  refine enterNested .outside 0 whole (by decide) fun linked ex => ?_
  simp only [NestedPiece.image] at linked ex
  x86_steps 3 linked ex room [frame, count, cell, Counts.unbias,
    Counts.low (show l < 2 ^ 32 by omega), Counts.signed (show l < 2 ^ 31 by omega)]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    by simp [NestedKept, put_apply], ?_, ?_⟩
  · exact StackBlock.spots_cover (os := [(32#64, 8), (24#64, 8)]) (by spot_changes) (by decide)
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨BitVec.add_comm _ _, trivial⟩

/-- The bounds of the redeem script. -/
theorem nestedBounds (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (count : r 2 = heldSize l) (small : l ≤ 520)
    (short : l ≤ 28 → dst = sp + 240#64) (cell : readLE m (sp + 24#64) 8 = sp + 240#64)
    (long : ¬l ≤ 28 → readLE m (sp + 240#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 2996, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3030 ∧ t.fsBase = fs ∧ NestedKept r t ∧
      Changes (spots sp [(24#64, 16)]) m t.mem ∧
      Cells t.mem sp [(24#64, 8, dst + word l), (32#64, 8, dst)]) := by
  by_cases le : l ≤ 28
  · exact boundsShort linked room frame count le (short le) cell
  · exact boundsLong linked room frame count le small (long le)

/-- operator new is asked for the bytes. -/
theorem nestedAsk (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (small : l ≤ 520) (some : l ≠ 0)
    (cells : Cells m sp [(24#64, 8, a + word l), (32#64, 8, a)]) :
    CheckedArrives p ⟨verifyEntry + 3030, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(8#64, 8), (208#64, 24)]) m heap ∧
      Cells heap sp [(8#64, 8, word l)] ∧
      Calling sp fs r heap (HeapService.new).base (verifyEntry + 3107) t ∧
      t.regs 7 = word l) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3030 = NestedPiece.nested.base + 77 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨c0, c1⟩ := cells
  x86_steps 4 linked ex room [frame, c0, c1, Counts.span, Counts.distance,
    Counts.low (show l < 2 ^ 32 by omega), Counts.signed (show l < 2 ^ 31 by omega)]
  have sign : decide ((BitVec.truncate 32 (word l)).toInt < 0) = false := by
    rw [decide_eq_false_iff_not, BitVec.toInt_eq_toNat_of_lt (by simp [word]; omega)]
    omega
  have pos : (word l == 0#64) = false := by
    have := Counts.same (n := l) (k := 0) (by omega) (by decide)
    simpa [some] using this
  simp only [sign, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, pos, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [top, frame]
  refine ⟨by dsimp only; decide, _, .refl, _, ?_, ?_,
    ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩
  · exact StackBlock.spots_cover
      (os := [(224#64, 8), (208#64, 8), (216#64, 8), (8#64, 8)]) (by spot_changes) (by decide)
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads

/-- The block is there. The loop starts. -/
theorem nestedGranted {new keep : Word} (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (at_ : r 0 = new) (small : l ≤ 520) (some : l ≠ 0)
    (cells : Cells m sp [(8#64, 8, word l), (24#64, 8, a + word l), (32#64, 8, a),
      (56#64, 8, keep)]) :
    CheckedArrives p ⟨verifyEntry + 3107, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3162 ∧ t.fsBase = fs ∧ NestedKept r t ∧ t.regs 0 = new ∧
      t.regs 1 = 0 ∧ t.regs 2 = word l ∧ t.regs 7 = a ∧ t.regs 10 = keep ∧
      Changes (spots sp [(208#64, 24)]) m t.mem ∧
      Cells t.mem sp [(208#64, 8, new), (224#64, 8, new + word l)]) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3107 = NestedPiece.nested.base + 154 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨c0, c1, c2, c3⟩ := cells
  have other : (a == a + word l) = false := by
    have := Counts.differ a (n := l) (by omega) (by omega)
    rw [Bool.eq_false_iff, ne_eq, beq_iff_eq] at this ⊢
    exact fun eq => this eq.symm
  x86_steps 3 linked ex room [frame, at_, c0, c1, c2, c3, other, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, at_, c0, c1, c2, c3, Counts.distance] 209
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    by simp [NestedKept, put_apply], at_, zeroLow, rfl, rfl, rfl, ?_, ?_⟩
  · exact StackBlock.spots_cover (os := [(208#64, 8), (224#64, 8)]) (by spot_changes) (by decide)
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨trivial, BitVec.add_comm _ _⟩

/-- One byte is copied. -/
private theorem nestedByte {q : Word} {i : Nat} (linked : Linked p m) (into : r 0 = q)
    (at_ : r 1 = word i) (size : r 2 = word l) (from_ : r 7 = a) (small : l ≤ 520) (lt : i < l)
    (read : UserSpan p.readable (a + word i) 1) (write : UserSpan p.writable (q + word i) 1) :
    CheckedArrives p ⟨verifyEntry + 3162, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 = l then verifyEntry + 3179 else verifyEntry + 3162) ∧ t.fsBase = fs ∧
      t.regs 1 = word (i + 1) ∧ (∀ j, j ≠ 1 → j ≠ 6 → t.regs j = r j) ∧
      t.mem = storeLE 1 m (q + word i) (readLE m (a + word i) 1)) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3162 = NestedPiece.nested.base + 209 by decide]
  x86_steps 2 linked ex linked [from_, into, at_, size]
  rw [show word i + 1#64 = word (i + 1) from Counts.add i 1]
  have test : (!word l == word (i + 1)) = !decide (i + 1 = l) := by
    rw [Counts.same (by omega) (by omega)]
    simp [eq_comm]
  by_cases last : i + 1 = l
  · simp only [test, decide_eq_true last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [last, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, last ▸ rfl,
      fun j one six => by simp [put_apply, one, six], rfl⟩
  · simp only [test, last, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl,
      fun j one six => by simp [put_apply, one, six], rfl⟩

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (m : Memory) (a : Word) :
    ((readLE m a 1).truncate 8 : BitVec 8) = m a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- The loop copies all bytes. -/
theorem nestedCopy {q : Word} (linked : Linked p m) (into : r 0 = q) (zero : r 1 = 0)
    (size : r 2 = word l) (from_ : r 7 = a) (small : l ≤ 520) (some : l ≠ 0)
    (read : UserSpan p.readable a l) (write : UserSpan p.writable q l)
    (apart : Apart (q, l) (a, l)) :
    CheckedArrives p ⟨verifyEntry + 3162, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3179 ∧ t.fsBase = fs ∧ ByteCopy m t.mem q a l l ∧
      ∀ j, j ≠ 1 → j ≠ 6 → t.regs j = r j) := by
  suffices ∀ i ≤ l, ∃ t, CheckedTrace p ⟨verifyEntry + 3162, r, f, m, fs⟩ t ∧
      t.pc = (if i = l then verifyEntry + 3179 else verifyEntry + 3162) ∧ t.fsBase = fs ∧
      ByteCopy m t.mem q a l i ∧ t.regs 1 = word i ∧ ∀ j, j ≠ 1 → j ≠ 6 → t.regs j = r j by
    obtain ⟨t, path, pc, tls, copied, -, kept⟩ := this l le_rfl
    exact ⟨by dsimp only; decide, t, path, pc.trans (ite_eq_left rfl), tls, copied, kept⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, rfl, .start, zero, fun _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, f', heap, fs'⟩, path, pc, tls, copied, index, kept⟩ := ih (by omega)
    obtain rfl : c = verifyEntry + 3162 := pc.trans (ite_eq_right (by omega))
    obtain rfl : fs' = fs := tls
    obtain ⟨-, t, step, pc', tls', index', kept', mem⟩ := nestedByte (fs := fs') (f := f')
      (linked.changes copied.changes (List.forall_mem_singleton.mpr write))
      ((kept 0 (by decide) (by decide)).trans into) index
      ((kept 2 (by decide) (by decide)).trans size)
      ((kept 7 (by decide) (by decide)).trans from_) small (by omega)
      (read.field i 1 (by omega)) (write.field i 1 (by omega))
    refine ⟨t, path.trans step, pc', tls', ?_, index', fun j one six =>
      (kept' j one six).trans (kept j one six)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart.reads _ (byte_low ..)

/-- The end of the vector is stored, and the push is asked for. -/
theorem nestedPush {new keep : Word} (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 752#64) (at_ : r 0 = new) (size : r 2 = word l)
    (r10 : r 10 = keep) (cell : readLE m (sp + 0#64) 8 = sp + 272#64) :
    CheckedArrives p ⟨verifyEntry + 3179, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(32#64, 8), (56#64, 8), (216#64, 8)]) m heap ∧
      Cells heap sp [(32#64, 8, sp + 208#64), (56#64, 8, keep), (216#64, 8, new + word l)] ∧
      Calling sp fs r heap push (verifyEntry + 3225) t ∧
      t.regs 7 = sp + 272#64 ∧ t.regs 6 = sp + 208#64) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3179 = NestedPiece.nested.base + 226 by decide]
  rw [BitVec.add_zero] at cell
  x86_steps 4 linked ex room [top, frame, at_, size, r10, cell]
  refine ⟨by dsimp only; decide, _, .refl, _, ?_, ?_,
    ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩
  · exact StackBlock.spots_cover (os := [(56#64, 8), (216#64, 8), (32#64, 8)])
      (by spot_changes) (by decide)
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    simp only [and_self]

end BtcLean.Impl.ISA.X86.ScriptHash
