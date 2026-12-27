import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.NestedCode
import BtcLean.Impl.ISA.X86.NestedReleaseCode

/-!
  # The comparison with the unlocking script on x86-64

  For a nested witness program the unlocking script must be exactly the push
  of the redeem script. VerifyScript compares the sizes and then the bytes.
  Each script can be short, with its bytes in the object, or long.

  Checked claims:
  * Scripts of different sizes are a mismatch.
  * For equal sizes the loop finds out if all bytes are equal.
  * In both cases the copy of the redeem script is released next.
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

variable {p : Permissions} {m : Memory} {fs sp obj sig d s vec keep : Word} {n k : Nat}
  {r : Nat → Word} {f : Flags}

/-- The state after the comparison of the sizes. -/
def SizesCompared (r : Nat → Word) (m : Memory) (fs vec d s keep : Word) (n k : Nat)
    (t : State) : Prop :=
  t.fsBase = fs ∧ NestedKept r t ∧ t.regs 1 = vec ∧ t.mem = m ∧
    if k = n then t.pc = verifyEntry + 3319 ∧ t.regs 0 = word n ∧ t.regs 2 = 0 ∧ t.regs 6 = d ∧
      t.regs 7 = s ∧ t.regs 10 = keep
    else t.pc = verifyEntry + 3647

/-- The end of all ways for equal sizes. -/
private theorem sizesEqual (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 56#64) 8 = keep) (r0 : r 0 = word n + s)
    (r7 : r 7 = s) :
    CheckedArrives p ⟨verifyEntry + 3285, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3319 ∧ t.fsBase = fs ∧ t.regs 0 = word n ∧ t.regs 2 = 0 ∧
      t.regs 10 = keep ∧ (∀ j, j ≠ 0 → j ≠ 2 → j ≠ 10 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3285 = NestedPiece.nested.base + 332 by decide]
  x86_steps 1 linked ex room [frame, cell, r0, r7, BitVec.add_right_neg]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, zeroLow, rfl,
    fun j a b c => by simp [put_apply, a, b, c], rfl⟩

/-- A jump to the common end. -/
private theorem toEnd (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (same : k = n)
    (cell : readLE m (sp + 56#64) 8 = keep) {pc : Word} (at_ : pc = verifyEntry + 3285)
    {g : Nat → Word} (frame : g 5 = sp + 752#64) (g0 : g 0 = word n + s) (g7 : g 7 = s)
    (g6 : g 6 = d) (g1 : g 1 = vec) (kept : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], g j = r j) :
    CheckedArrives p ⟨pc, g, f, m, fs⟩ (SizesCompared r m fs vec d s keep n k) := by
  subst at_
  obtain ⟨user, t, path, pcT, tlsT, t0, t2, t10, regs, memT⟩ := sizesEqual (f := f) (fs := fs)
    linked room frame cell g0 g7
  refine ⟨user, t, path, tlsT, fun j mem => (regs j ?_ ?_ ?_).trans (kept j mem),
    (regs 1 (by decide) (by decide) (by decide)).trans g1, memT, ?_⟩
  · rintro rfl; revert mem; decide
  · rintro rfl; revert mem; decide
  · rintro rfl; revert mem; decide
  rw [ite_eq_left same]
  exact ⟨pcT, t0, t2, (regs 6 (by decide) (by decide) (by decide)).trans g6,
    (regs 7 (by decide) (by decide) (by decide)).trans g7, t10⟩

/-- Both scripts are short. -/
private theorem sizesShort (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r0 : r 0 = obj)
    (cells : Cells m sp [(32#64, 8, vec), (56#64, 8, keep), (72#64, 8, sig)])
    (readObj : UserSpan p.readable (obj + 28#64) 4) (readSig : UserSpan p.readable (sig + 28#64) 4)
    (left : readLE m (obj + 28#64) 4 = word n) (inline : n ≤ 28)
    (right : readLE m (sig + 28#64) 4 = word k) (inline' : k ≤ 28) :
    CheckedArrives p ⟨verifyEntry + 3225, r, f, m, fs⟩
      (SizesCompared r m fs vec obj sig keep n k) := by
  have whole := linked
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3225 = NestedPiece.nested.base + 272 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨c0, c1, c2⟩ := cells
  have low := Counts.low (n := n) (by omega)
  have low' := Counts.low (n := k) (by omega)
  x86_steps 1 linked ex room [frame, r0, c0, left, Counts.signed (show n < 2 ^ 31 by omega), low,
    Counts.low28, Counts.value (show n < 2 ^ 64 by omega), Counts.inline (show n < 2 ^ 64 by omega),
    inline, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, c2, right, low', Counts.low28,
    Counts.value (show k < 2 ^ 64 by omega), Counts.inline (show k < 2 ^ 64 by omega),
    inline', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [low, low', Counts.same (show k < 2 ^ 64 by omega)
    (show n < 2 ^ 64 by omega)]
  by_cases same : k = n
  · simp only [same, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [frame, c2] 332
    exact toEnd whole room rfl c1 (by decide) frame (BitVec.add_comm _ _) rfl rfl rfl
      (by simp [put_apply])
  · simp only [same, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [NestedKept, put_apply], rfl, rfl,
      by rw [ite_eq_right same]; dsimp only; decide⟩

/-- The unlocking script is long. -/
private theorem sizesSigLong (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r0 : r 0 = obj)
    (cells : Cells m sp [(32#64, 8, vec), (56#64, 8, keep), (72#64, 8, sig)])
    (readObj : UserSpan p.readable (obj + 28#64) 4) (readSig : UserSpan p.readable (sig + 28#64) 4)
    (readPtr : UserSpan p.readable sig 8) (left : readLE m (obj + 28#64) 4 = word n)
    (inline : n ≤ 28) (right : readLE m (sig + 28#64) 4 = word (k + 29))
    (ptr : readLE m sig 8 = s) (small : k ≤ 1048576) :
    CheckedArrives p ⟨verifyEntry + 3225, r, f, m, fs⟩
      (SizesCompared r m fs vec obj s keep n k) := by
  have whole := linked
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3225 = NestedPiece.nested.base + 272 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨c0, c1, c2⟩ := cells
  have low := Counts.low (n := n) (by omega)
  have low' := Counts.low (n := k) (by omega)
  have same_ := Counts.same (n := n) (k := k) (by omega) (by omega)
  x86_steps 1 linked ex room [frame, r0, c0, left, Counts.signed (show n < 2 ^ 31 by omega), low,
    Counts.low28, Counts.value (show n < 2 ^ 64 by omega), Counts.inline (show n < 2 ^ 64 by omega),
    inline, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, c2, right, Counts.low (show k + 29 < 2 ^ 32 by omega),
    Counts.low28, Counts.value (show k + 29 < 2 ^ 64 by omega),
    Counts.inline (show k + 29 < 2 ^ 64 by omega), Counts.biased, Bool.not_false, ↓reduceIte]
  refine enterNested .outside 161 whole (by decide) fun linked ex => ?_
  simp only [NestedPiece.image] at linked ex
  x86_steps 1 linked ex room [low, low', Counts.unbias, same_]
  by_cases same : n = k
  · simp only [same, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [frame, c2, ptr] 178
    x86_steps 1 linked ex room []
    exact toEnd whole room rfl c1 (by decide) frame (by simp [put_apply]) rfl rfl rfl
      (by simp [put_apply])
  · simp only [same, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [NestedKept, put_apply], rfl, rfl,
      by rw [ite_eq_right (Ne.symm same)]; dsimp only; decide⟩

/-- The expected script is long. -/
private theorem sizesLong (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r0 : r 0 = obj)
    (cells : Cells m sp [(32#64, 8, vec), (56#64, 8, keep), (72#64, 8, sig)])
    (readObj : UserSpan p.readable (obj + 28#64) 4) (readSig : UserSpan p.readable (sig + 28#64) 4)
    (readPtr : UserSpan p.readable obj 8) (left : readLE m (obj + 28#64) 4 = word (n + 29))
    (ptr : readLE m obj 8 = d) (few : n ≤ 100000)
    (right : readLE m (sig + 28#64) 4 = word k) (inline' : k ≤ 28) :
    CheckedArrives p ⟨verifyEntry + 3225, r, f, m, fs⟩
      (SizesCompared r m fs vec d sig keep n k) := by
  have whole := linked
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3225 = NestedPiece.nested.base + 272 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨c0, c1, c2⟩ := cells
  have low := Counts.low (n := n) (by omega)
  have low' := Counts.low (n := k) (by omega)
  have same_ := Counts.same (n := k) (k := n) (by omega) (by omega)
  x86_steps 1 linked ex room [frame, r0, c0, left, Counts.signed (show n + 29 < 2 ^ 31 by omega),
    Counts.low (show n + 29 < 2 ^ 32 by omega), Counts.low28,
    Counts.value (show n + 29 < 2 ^ 64 by omega), Counts.inline (show n + 29 < 2 ^ 64 by omega),
    Counts.biased, Bool.not_false, ↓reduceIte]
  refine enterNested .outside 186 whole (by decide) fun linked ex => ?_
  simp only [NestedPiece.image] at linked ex
  x86_steps 1 linked ex room [frame, c2, right, low', Counts.unbias, low, Counts.low28,
    Counts.value (show k < 2 ^ 64 by omega), Counts.inline (show k < 2 ^ 64 by omega),
    inline', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [low, low', same_]
  by_cases same : k = n
  · simp only [same, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [ptr]
    refine enterNested .nested 322 whole (by decide) fun linked ex => ?_
    simp only [NestedPiece.image] at linked ex
    x86_steps 1 linked ex room [frame, c2] 332
    exact toEnd whole room rfl c1 (by decide) frame (BitVec.add_comm _ _) rfl rfl rfl
      (by simp [put_apply])
  · simp only [same, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [NestedKept, put_apply], rfl, rfl,
      by rw [ite_eq_right same]; dsimp only; decide⟩

/-- Both scripts are long. -/
private theorem sizesBoth (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r0 : r 0 = obj)
    (cells : Cells m sp [(32#64, 8, vec), (56#64, 8, keep), (72#64, 8, sig)])
    (readObj : UserSpan p.readable (obj + 28#64) 4) (readSig : UserSpan p.readable (sig + 28#64) 4)
    (readPtr : UserSpan p.readable obj 8) (left : readLE m (obj + 28#64) 4 = word (n + 29))
    (ptr : readLE m obj 8 = d) (few : n ≤ 100000) (readPtr' : UserSpan p.readable sig 8)
    (right : readLE m (sig + 28#64) 4 = word (k + 29)) (ptr' : readLE m sig 8 = s)
    (small : k ≤ 1048576) :
    CheckedArrives p ⟨verifyEntry + 3225, r, f, m, fs⟩
      (SizesCompared r m fs vec d s keep n k) := by
  have whole := linked
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3225 = NestedPiece.nested.base + 272 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨c0, c1, c2⟩ := cells
  have low := Counts.low (n := n) (by omega)
  have big := Counts.low (n := n + 29) (by omega)
  have big' := Counts.low (n := k + 29) (by omega)
  have same_ := Counts.same (n := n + 29) (k := k + 29) (by omega) (by omega)
  x86_steps 1 linked ex room [frame, r0, c0, left, Counts.signed (show n + 29 < 2 ^ 31 by omega),
    big, Counts.low28, Counts.value (show n + 29 < 2 ^ 64 by omega),
    Counts.inline (show n + 29 < 2 ^ 64 by omega), Counts.biased, Bool.not_false, ↓reduceIte]
  refine enterNested .outside 186 whole (by decide) fun linked ex => ?_
  simp only [NestedPiece.image] at linked ex
  x86_steps 1 linked ex room [frame, c2, right, big', Counts.unbias, low, Counts.low28,
    Counts.value (show k + 29 < 2 ^ 64 by omega), Counts.inline (show k + 29 < 2 ^ 64 by omega),
    Counts.biased, Bool.not_false, ↓reduceIte]
  x86_steps 1 linked ex room [big, big', same_]
  by_cases same : k = n
  · simp only [same, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [frame, c2, ptr, ptr', Counts.signed (show n < 2 ^ 31 by omega)]
    x86_steps 1 linked ex room []
    exact toEnd whole room rfl c1 (by decide) frame rfl rfl rfl rfl (by simp [put_apply])
  · have other : ¬n + 29 = k + 29 := by omega
    simp only [other, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [NestedKept, put_apply], rfl, rfl,
      by rw [ite_eq_right same]; dsimp only; decide⟩

/-- The sizes are compared for every form of the two scripts. -/
theorem compareSizes (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r0 : r 0 = obj)
    (cells : Cells m sp [(32#64, 8, vec), (56#64, 8, keep), (72#64, 8, sig)])
    (expected : Storage m obj d n) (given : Storage m sig s k)
    (readObj : UserSpan p.readable obj 32) (readSig : UserSpan p.readable sig 32)
    (few : n ≤ 100000) (small : k ≤ 1048576) :
    CheckedArrives p ⟨verifyEntry + 3225, r, f, m, fs⟩
      (SizesCompared r m fs vec d s keep n k) := by
  have o28 := readObj.at_ 28#64 4 (by decide)
  have s28 := readSig.at_ 28#64 4 (by decide)
  have o0 := readObj.head 8 (by decide)
  have s0 := readSig.head 8 (by decide)
  rcases expected with ⟨left, inline, rfl⟩ | ⟨left, ptr⟩ <;>
    rcases given with ⟨right, inline', rfl⟩ | ⟨right, ptr'⟩
  · exact sizesShort linked room frame r0 cells o28 s28 left inline right inline'
  · exact sizesSigLong linked room frame r0 cells o28 s28 s0 left inline right ptr' small
  · exact sizesLong linked room frame r0 cells o28 s28 o0 left ptr few right inline'
  · exact sizesBoth linked room frame r0 cells o28 s28 o0 left ptr few s0 right ptr' small

/-- The flags of a byte comparison. -/
private theorem sameByte (a b : Word) :
    (readLE m a 1 <<< 56 == readLE m b 1 <<< 56) = decide (m a = m b) := by
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte]
  generalize m a = x
  generalize m b = y
  bv_decide

/-- One byte is compared. -/
private theorem compareByte {i : Nat} (linked : Linked p m) (r0 : r 0 = word n) (r2 : r 2 = word i)
    (r6 : r 6 = d) (r7 : r 7 = s) (small : n ≤ 100000) (bound : i ≤ n)
    (readD : UserSpan p.readable d n) (readS : UserSpan p.readable s n) :
    CheckedArrives p ⟨verifyEntry + 3319, r, f, m, fs⟩ (fun t =>
      t.fsBase = fs ∧ (∀ j, j ≠ 2 → j ≠ 8 → t.regs j = r j) ∧ t.mem = m ∧
      if i = n then t.pc = verifyEntry + 3324 else
        if m (s + word i) = m (d + word i) then
          t.pc = verifyEntry + 3319 ∧ t.regs 2 = word (i + 1)
        else t.pc = verifyEntry + 3640) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3319 = NestedPiece.nested.base + 366 by decide]
  x86_steps 1 linked ex linked [r0, r2, Counts.same (show n < 2 ^ 64 by omega)
    (show i < 2 ^ 64 by omega)]
  by_cases last : n = i
  · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, fun _ _ _ => rfl, rfl, by dsimp only; decide⟩
  · simp only [last, Ne.symm last, decide_false, Bool.not_false, ↓reduceIte]
    x86_steps 1 linked ex linked [r0, r2, r6, r7]
    refine ⟨readS.field i 1 (by omega), readD.field i 1 (by omega), ?_⟩
    rw [sameByte]
    by_cases same : m (s + word i) = m (d + word i)
    · simp only [same, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, fun j two eight => by
        simp [put_apply, two, eight], rfl, rfl, Counts.add i 1⟩
    · simp only [same, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, fun j two eight => by
        simp [put_apply, two, eight], rfl, by dsimp only; decide⟩

/-- All bytes are compared. -/
private theorem compareBytes (linked : Linked p m) (r0 : r 0 = word n) (r2 : r 2 = 0)
    (r6 : r 6 = d) (r7 : r 7 = s) (small : n ≤ 100000) (readD : UserSpan p.readable d n)
    (readS : UserSpan p.readable s n) :
    CheckedArrives p ⟨verifyEntry + 3319, r, f, m, fs⟩ (fun t =>
      t.fsBase = fs ∧ (∀ j, j ≠ 2 → j ≠ 8 → t.regs j = r j) ∧ t.mem = m ∧
      ((∀ i < n, m (s + word i) = m (d + word i)) ∧ t.pc = verifyEntry + 3324 ∨
        ¬(∀ i < n, m (s + word i) = m (d + word i)) ∧ t.pc = verifyEntry + 3640)) := by
  suffices ∀ e i, i + e = n → ∀ g f, (∀ j, j ≠ 2 → j ≠ 8 → g j = r j) → g 2 = word i →
      (∀ j < i, m (s + word j) = m (d + word j)) →
      CheckedArrives p ⟨verifyEntry + 3319, g, f, m, fs⟩ (fun t =>
        t.fsBase = fs ∧ (∀ j, j ≠ 2 → j ≠ 8 → t.regs j = r j) ∧ t.mem = m ∧
        ((∀ i < n, m (s + word i) = m (d + word i)) ∧ t.pc = verifyEntry + 3324 ∨
          ¬(∀ i < n, m (s + word i) = m (d + word i)) ∧ t.pc = verifyEntry + 3640)) from
    this n 0 (by omega) r f (fun _ _ _ => rfl) r2 fun j lt => absurd lt (by omega)
  intro e
  induction e with
  | zero =>
    intro i total g f kept g2 before
    obtain ⟨user, t, path, tls, regs, mem, pc⟩ := compareByte (f := f) (fs := fs) linked
      ((kept 0 (by decide) (by decide)).trans r0) g2
      ((kept 6 (by decide) (by decide)).trans r6) ((kept 7 (by decide) (by decide)).trans r7)
      small (by omega) readD readS
    obtain rfl : i = n := by omega
    exact ⟨user, t, path, tls, fun j a b => (regs j a b).trans (kept j a b), mem,
      .inl ⟨before, by simpa using pc⟩⟩
  | succ e ih =>
    intro i total g f kept g2 before
    obtain ⟨user, t, path, tls, regs, mem, pc⟩ := compareByte (f := f) (fs := fs) linked
      ((kept 0 (by decide) (by decide)).trans r0) g2
      ((kept 6 (by decide) (by decide)).trans r6) ((kept 7 (by decide) (by decide)).trans r7)
      small (by omega) readD readS
    rw [ite_eq_right (by omega)] at pc
    by_cases same : m (s + word i) = m (d + word i)
    · rw [ite_eq_left same] at pc
      obtain ⟨pc2, g', f', m', fs'⟩ := t
      dsimp only at *
      obtain ⟨rfl, t2⟩ := pc
      subst tls mem
      obtain ⟨-, w, path2, post⟩ := ih (i + 1) (by omega) g' f'
        (fun j a b => (regs j a b).trans (kept j a b)) t2 fun j lt => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
          · exact before j lt
          · exact same
      exact ⟨user, w, path.trans path2, post⟩
    · rw [ite_eq_right same] at pc
      exact ⟨user, t, path, tls, fun j a b => (regs j a b).trans (kept j a b), mem,
        .inr ⟨fun all => same (all i (by omega)), pc⟩⟩

/-- After a match the copy of the redeem script is released. -/
private theorem releaseMatch (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 752#64) (r1 : r 1 = vec) (r10 : r 10 = keep)
    (cell : readLE m (sp + 56#64) 8 = keep) :
    CheckedArrives p ⟨verifyEntry + 3324, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m Witness.releaseEntry (verifyEntry + 3339) t ∧ t.regs 7 = vec) := by
  have ex := (linkedNested linked .nested).2
  replace linked := (linkedNested linked .nested).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3324 = NestedPiece.nested.base + 371 by decide]
  x86_steps 2 linked ex room [top, frame, r1, r10]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq, store_same cell]; rfl, by rw [linkSlot_eq]; rfl,
    by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- After a mismatch it is released as well. -/
private theorem releaseOther (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp) (r1 : r 1 = vec) :
    CheckedArrives p ⟨verifyEntry + 3647, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m Witness.releaseEntry (verifyEntry + 3655) t ∧ t.regs 7 = vec) := by
  have ex := (linkedNested linked .outside).2
  replace linked := (linkedNested linked .outside).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3647 = NestedPiece.outside.base + 97 by decide]
  x86_steps 1 linked ex room [top, r1]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- A byte mismatch first restores a register. -/
private theorem byteMismatch (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r10 : r 10 = keep) (cell : readLE m (sp + 56#64) 8 = keep) :
    CheckedArrives p ⟨verifyEntry + 3640, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3647 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedNested linked .outside).2
  replace linked := (linkedNested linked .outside).1
  simp only [NestedPiece.image] at linked ex
  rw [show verifyEntry + 3640 = NestedPiece.outside.base + 90 by decide]
  x86_steps 1 linked ex room [frame, r10]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl,
    store_same cell⟩

/-- A call after some steps that keep the registers. -/
private theorem callingFrom {g : Nat → Word} {pc back : Word} {u : State}
    (call : Calling sp fs g m pc back u) (kept : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], g j = r j) :
    Calling sp fs r m pc back u := by
  obtain ⟨c3, c5, c12, c13, c14, c15⟩ := calleeSaved_all.mp call.kept
  exact { call with kept := calleeSaved_all.mpr ⟨c3.trans (kept 3 (by decide)),
    c5.trans (kept 5 (by decide)), c12.trans (kept 12 (by decide)),
    c13.trans (kept 13 (by decide)), c14.trans (kept 14 (by decide)),
    c15.trans (kept 15 (by decide))⟩ }

/-- The two scripts are compared, and the copy of the redeem script is
released. The return address shows the result. -/
theorem comparePush {bytes given : List UInt8} (linked : Linked p m)
    (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp) (frame : r 5 = sp + 752#64)
    (r0 : r 0 = obj)
    (cells : Cells m sp [(32#64, 8, vec), (56#64, 8, keep), (72#64, 8, sig)])
    (left : Storage m obj d bytes.length) (right : Storage m sig s given.length)
    (readObj : UserSpan p.readable obj 32) (readSig : UserSpan p.readable sig 32)
    (readD : UserSpan p.readable d bytes.length) (readS : UserSpan p.readable s given.length)
    (few : bytes.length ≤ 100000) (small : given.length ≤ 1048576)
    (at_ : ShaReply.argument m d (word bytes.length) = bytes)
    (at' : ShaReply.argument m s (word given.length) = given) :
    CheckedArrives p ⟨verifyEntry + 3225, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m Witness.releaseEntry
        (if given = bytes then verifyEntry + 3339 else verifyEntry + 3655) t ∧
      t.regs 7 = vec) := by
  obtain ⟨user, t, path, tls, kept, t1, mem, rest⟩ := compareSizes (f := f) (fs := fs) linked room
    frame r0 cells left right readObj readSig few small
  have cell : readLE m (sp + 56#64) 8 = keep := cells (56#64, 8, keep) (by simp)
  have other : ∀ {g : Nat → Word} {f : Flags}, g 1 = vec → NestedKept r ⟨0, g, f, m, fs⟩ →
      given ≠ bytes → CheckedArrives p ⟨verifyEntry + 3647, g, f, m, fs⟩ (fun t =>
        Calling sp fs r m Witness.releaseEntry
          (if given = bytes then verifyEntry + 3339 else verifyEntry + 3655) t ∧
        t.regs 7 = vec) := by
    intro g f g1 kept ne
    obtain ⟨user, w, path, call, w7⟩ := releaseOther (f := f) (fs := fs) linked room
      ((kept 4 (by decide)).trans top) g1
    rw [ite_eq_right ne]
    exact ⟨user, w, path, callingFrom call kept, w7⟩
  obtain ⟨pc, g, f', m', fs'⟩ := t
  dsimp only at *
  subst tls mem
  by_cases same : given.length = bytes.length
  · rw [ite_eq_left same] at rest
    obtain ⟨rfl, g0, g2, g6, g7, g10⟩ := rest
    obtain ⟨-, w, path2, tls, regs, mem, ⟨all, pc⟩ | ⟨bad, pc⟩⟩ := compareBytes (f := f')
      (fs := fs') linked g0 g2 g6 g7 few readD (same ▸ readS)
    · have eq : given = bytes := by
        rw [← at', ← at_, same]
        exact slice_congr (by omega) all
      obtain ⟨pc', g', f2, m2, fs2⟩ := w
      dsimp only at *
      subst pc tls mem
      have kept' (j : Nat) (mem : j ∈ [3, 4, 5, 12, 13, 14, 15]) : g' j = r j :=
        (regs j (by rintro rfl; revert mem; decide) (by rintro rfl; revert mem; decide)).trans
          (kept j mem)
      obtain ⟨-, v, path3, call, v7⟩ := releaseMatch (f := f2) (fs := fs2) linked room
        ((kept' 4 (by decide)).trans top) ((kept' 5 (by decide)).trans frame)
        ((regs 1 (by decide) (by decide)).trans t1) ((regs 10 (by decide) (by decide)).trans g10)
        cell
      rw [ite_eq_left eq]
      exact ⟨user, v, path.trans (path2.trans path3), callingFrom call kept', v7⟩
    · have ne : given ≠ bytes := by
        rintro rfl
        refine bad fun i lt => ?_
        rw [slice_byte at_ lt, slice_byte at' lt]
      obtain ⟨pc', g', f2, m2, fs2⟩ := w
      dsimp only at *
      subst pc tls mem
      have kept' (j : Nat) (mem : j ∈ [3, 4, 5, 12, 13, 14, 15]) : g' j = r j :=
        (regs j (by rintro rfl; revert mem; decide) (by rintro rfl; revert mem; decide)).trans
          (kept j mem)
      obtain ⟨-, v, path3, pc, tls, regs3, mem⟩ := byteMismatch (f := f2) (fs := fs2) linked room
        ((kept' 5 (by decide)).trans frame) ((regs 10 (by decide) (by decide)).trans g10) cell
      obtain ⟨pc', g3, f3, m3, fs3⟩ := v
      dsimp only at *
      subst pc tls mem
      obtain ⟨-, x, path4, post⟩ := other (f := f3)
        ((regs3 1).trans ((regs 1 (by decide) (by decide)).trans t1))
        (fun j mem => (regs3 j).trans (kept' j mem)) ne
      exact ⟨user, x, path.trans (path2.trans (path3.trans path4)), post⟩
  · rw [ite_eq_right same] at rest
    subst rest
    obtain ⟨-, x, path2, post⟩ := other (f := f') t1 kept fun eq => same (congrArg _ eq)
    exact ⟨user, x, path.trans path2, post⟩

end BtcLean.Impl.ISA.X86.ScriptHash
