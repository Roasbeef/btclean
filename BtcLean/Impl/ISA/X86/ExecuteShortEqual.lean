import BtcLean.Impl.ISA.X86.ExecuteSmallEqual

/-!
  # The x86-64 comparison of one to seven bytes at any address

  For fewer than eight bytes, memequal loads a whole word. If the bytes are close to
  the end of a block of 256 bytes, then the word ends with them. Otherwise it starts
  with them. So the load never leaves the block.

  Checked claims:
  * If a program can read whole blocks, then it can do this load.
  * The comparison looks only at the requested bytes, in all four cases.
  * So memequal compares any two byte strings of 1 to 63 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs a b : Word} {n : Nat}

/-- The bytes that memequal reads for `n` bytes at `a`. -/
def Loads (p : Permissions) (a : Word) (n : Nat) : Prop :=
  if n < 8 then
    if (a <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat then UserSpan p.readable a 8
    else UserSpan p.readable (a + word n + -8) 8
  else UserSpan p.readable a n

/-- If one byte of a block of 256 bytes is readable, then all its bytes are. Every page
of memory has this property. -/
def Blocks (p : Permissions) : Prop :=
  ∀ x y : Word, x.toNat / 256 = y.toNat / 256 → p.readable x → p.readable y

private theorem place_back (a : Word) {i : Nat} (short : n < 8) :
    a + word n + -8 + word (8 - n + i) = a + word i := by
  have split : word (8 - n + i) = word (8 - n) + word i := BitVec.ofNat_add _ _
  have zero : word n + -8 + word (8 - n) = 0 := by
    interval_cases n <;> decide
  rw [split, ← BitVec.add_assoc, BitVec.add_assoc a, BitVec.add_assoc a, zero]
  exact congrArg (· + word i) (BitVec.add_zero a)

private theorem low_bits {x y : Word} (same : ∀ i, i < n →
    (x >>> (8 * (8 - n + i))).truncate 8 = (y >>> (8 * i)).truncate 8) (short : n < 8) :
    (x >>> (64 - 8 * n)).setWidth (8 * n) = y.setWidth (8 * n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  have one := congrArg (·.getLsbD (i % 8)) (same (i / 8) (by omega))
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    show i % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and] at one
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, lt, decide_true, Bool.true_and]
  rwa [show 8 * (8 - n + i / 8) + i % 8 = 64 - 8 * n + i by omega,
    show 8 * (i / 8) + i % 8 = i by omega] at one

/-- The word that ends with the bytes holds the same bytes, after a shift. -/
theorem back_load (short : n < 8) :
    (readLE m (a + word n + -8) 8 >>> (64 - 8 * n)).setWidth (8 * n) =
      (readLE m a 8).setWidth (8 * n) :=
  low_bits (fun i lt => by
    have one := byteOfWord m (a + word n + -8) ⟨8 - n + i, by omega⟩
    have two := byteOfWord m a ⟨i, by omega⟩
    rw [one, two, place_back a short]) short

/-- The last shift keeps the low bytes of the difference. -/
theorem low_sub (x y : Word) (short : n < 8) :
    (y - x) <<< (64 - 8 * n) = 0 ↔ x.setWidth (8 * n) = y.setWidth (8 * n) := by
  have apart : DisjointRead 8 8 0 8 := fun j (lt : j < 8) => by interval_cases j <;> decide
  obtain ⟨m, one, two⟩ : ∃ m : Memory, readLE m 0 8 = x ∧ readLE m 8 8 = y :=
    ⟨storeLE 8 (storeLE 8 (fun _ => 0) 0 x) 8 y,
      (apart.read_store _ _).trans (Scan.read_eight ..), Scan.read_eight ..⟩
  have same := (shiftedBytes (m := m) (a := 0) (b := 8) short).trans
    (equalLowBytes (m := m) (a := 0) (b := 8) (n := n) (by omega)).symm
  rwa [one, two] at same

private theorem low_side (x : Word) :
    (!(decide ((x <<< 56).toNat < ((248 : Word) <<< 56).toNat) ||
      (x <<< 56 == (248 : Word) <<< 56))) =
      !decide ((x <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat) := by
  generalize (248 : Word) <<< 56 = y
  generalize x <<< 56 = z
  have same : (z == y) = decide (z.toNat = y.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]
  rw [same, ← Bool.decide_or]
  exact congrArg _ (decide_eq_decide.mpr Nat.le_iff_lt_or_eq.symm)

/-- The comparison of fewer than eight bytes loads one word for each side, shifts the
other bytes away and compares. -/
theorem short_equal (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (left : r 6 = a) (right : r 7 = b) (len : r 3 = word n) (positive : 0 < n) (short : n < 8)
    (lhs : Loads p a n) (rhs : Loads p b n)
    (link : UserSpan p.readable (r 4) 8) (user : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64MemEqualBodyBase + 274, r, f, m, fs⟩ (EqualExit m r fs a b n) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size) :=
    Need.some.mpr exec
  have pos : word n ≠ 0 := by interval_cases n <;> decide
  have shift : (-(word n <<< 3)).toNat % 64 = 64 - 8 * n := by interval_cases n <;> decide
  have nz : 64 - 8 * n ≠ 0 := by omega
  have lim : (-8 : BitVec 8).zeroExtend 64 = (248 : Word) := rfl
  unfold Loads at lhs rhs
  rw [ite_eq_left short] at lhs rhs
  -- the last steps, for any two words with the right low bytes
  have finish (r' : Nat → Word) (f' : Flags) (x y : Word) (at₆ : r' 6 = x) (at₇ : r' 7 = y)
      (at₁ : r' 1 = -(word n <<< 3))
      (keep : r' 4 = r 4 ∧ r' 5 = r 5 ∧ r' 14 = r 14 ∧ r' 46 = r 46 ∧ r' 47 = r 47)
      (one : x.setWidth (8 * n) = (readLE m a 8).setWidth (8 * n))
      (two : y.setWidth (8 * n) = (readLE m b 8).setWidth (8 * n)) :
      RunToRet (some p) ⟨btcdAMD64MemEqualBodyBase + 329, r', f', m, fs⟩
        (EqualExit m r fs a b n) := by
    have verdict : (y - x) <<< (64 - 8 * n) = 0 ↔
        ∀ j : Nat, j < n → m (a + word j) = m (b + word j) := by
      rw [low_sub x y short, one, two]
      exact equalLowBytes (by omega)
    x86_block body
    simp only [at₁, at₆, at₇, shift, ite_eq_right nz, beq_iff_eq]
    refine ⟨trivial, trivial, by simpa [put_apply, keep.1] using link,
      by simpa [put_apply, keep.1] using user, ?_⟩
    unfold EqualExit
    simp only [put_apply, show (0 : Nat) ≠ 4 by decide, ite_true, ite_false, equalLow, keep,
      verdict]
    simp (config := { decide := true }) only [ite_false, true_and]
    split
    · exact ⟨iff_of_true rfl (by assumption), Or.inr rfl⟩
    exact ⟨iff_of_false (by decide) (by assumption), Or.inl rfl⟩
  -- the second word
  have second (r' : Nat → Word) (f' : Flags) (x : Word) (at₆ : r' 6 = x) (at₇ : r' 7 = b)
      (at₁ : r' 1 = -(word n <<< 3)) (at₃ : r' 3 = word n)
      (keep : r' 4 = r 4 ∧ r' 5 = r 5 ∧ r' 14 = r 14 ∧ r' 46 = r 46 ∧ r' 47 = r 47)
      (one : x.setWidth (8 * n) = (readLE m a 8).setWidth (8 * n)) :
      RunToRet (some p) ⟨btcdAMD64MemEqualBodyBase + 310, r', f', m, fs⟩
        (EqualExit m r fs a b n) := by
    x86_block body
    rw [at₇, lim, low_side]
    by_cases near : (b <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat
    · rw [ite_eq_left near] at rhs
      rw [decide_eq_true near, ite_eq_right (by decide)]
      x86_block body
      simp only [at₇, VectorFrame.zeroAdd, VectorFrame.addZero]
      refine ⟨rhs, ?_⟩
      rw [show 316#64 + (3#64 + (2#64 + BitVec.ofInt 64 8)) = 329#64 by decide]
      exact finish _ _ x _ (by simpa [put_apply] using at₆) (by simp [put_apply])
        (by simpa [put_apply] using at₁) (by simpa [put_apply] using keep) one rfl
    rw [ite_eq_right near] at rhs
    rw [decide_eq_false near, ite_eq_left (by decide)]
    x86_block body 329
    simp only [at₇, at₃, at₁, shift, VectorFrame.zeroAdd]
    rw [← BitVec.add_assoc b, show 321#64 + (5#64 + 3#64) = 329#64 by decide]
    exact ⟨rhs, finish _ _ x _ (by simpa [put_apply] using at₆) (by simp [put_apply])
      (by simpa [put_apply] using at₁) (by simpa [put_apply] using keep) one (back_load short)⟩
  x86_block body
  rw [len, ite_eq_right (by simpa using pos)]
  x86_block body
  rw [left, lim, low_side]
  by_cases near : (a <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat
  · rw [ite_eq_left near] at lhs
    rw [decide_eq_true near, ite_eq_right (by decide)]
    x86_block body
    simp only [left, VectorFrame.zeroAdd, VectorFrame.addZero]
    refine ⟨lhs, ?_⟩
    rw [show 297#64 + (3#64 + (2#64 + BitVec.ofInt 64 8)) = 310#64 by decide]
    exact second _ _ _ (by simp [put_apply]) (by simpa [put_apply] using right)
      (by simp [put_apply, len]) (by simpa [put_apply] using len) (by simp [put_apply]) rfl
  rw [ite_eq_right near] at lhs
  rw [decide_eq_false near, ite_eq_left (by decide)]
  x86_block body 310
  simp only [left, len, shift, VectorFrame.zeroAdd, VectorFrame.addZero]
  rw [← BitVec.add_assoc a, show 302#64 + (5#64 + 3#64) = 310#64 by decide]
  exact ⟨lhs, second _ _ _ (by simp [put_apply]) (by simpa [put_apply] using right)
    (by simp [put_apply]) (by simpa [put_apply] using len) (by simp [put_apply])
    (back_load short)⟩

/-- For eight or more bytes, memequal reads only the bytes that it compares. -/
theorem Loads.of_wide (wide : 8 ≤ n) (span : UserSpan p.readable a n) : Loads p a n := by
  unfold Loads
  rw [ite_eq_right (by omega)]
  exact span

private theorem low_byte (x : Word) : (x <<< 56).toNat = x.toNat % 256 * 2 ^ 56 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- If the program can read whole blocks, then memequal can load what it needs. -/
theorem Blocks.loads (blocks : Blocks p) (span : UserSpan p.readable a n) (positive : 0 < n) :
    Loads p a n := by
  obtain ⟨fits, read⟩ := span
  have at_ (j : Nat) (lt : a.toNat + j < 2 ^ 64) : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have first := read 0 positive
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at first
  have other (x : Word) (same : x.toNat / 256 = a.toNat / 256) :
      x.toNat < 2 ^ 47 ∧ p.readable x := by
    have := first.1
    exact ⟨by omega, blocks a x same.symm first.2⟩
  have limit : ((248 : Word) <<< 56).toNat = 248 * 2 ^ 56 := by decide
  unfold Loads
  split
  · rename_i short
    rw [low_byte, limit]
    split
    · rename_i near
      refine ⟨by have := first.1; omega, fun j lt => other _ ?_⟩
      rw [at_ j (by have := first.1; omega)]
      omega
    rename_i far
    have base : (a + word n + -8).toNat = a.toNat + n - 8 := by
      rw [BitVec.toNat_add, word, at_ n (by have := first.1; omega),
        show (-8 : Word).toNat = 2 ^ 64 - 8 by decide]
      have := first.1
      omega
    refine ⟨by have := first.1; omega, fun j lt => ?_⟩
    have place : (a + word n + -8 + BitVec.ofNat 64 j).toNat = a.toNat + n - 8 + j := by
      have := first.1
      rw [BitVec.toNat_add, base, BitVec.toNat_ofNat]
      omega
    by_cases low : n + j < 8
    · refine other _ ?_
      rw [place]
      omega
    have eq : a + word n + -8 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (n + j - 8) := by
      apply BitVec.eq_of_toNat_eq
      have := first.1
      rw [place, at_ _ (by omega)]
      omega
    rw [eq]
    exact read _ (by omega)
  exact ⟨fits, read⟩

/-- For 1 to 63 bytes at two addresses, memequal returns 1 in AL if and only if all bytes are
equal. -/
theorem memEqual_any (mapped : Mapped btcdAMD64MemEqualBase btcdAMD64MemEqual m)
    (ex : UserSpan p.executable btcdAMD64MemEqualBase btcdAMD64MemEqual.size)
    (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (distinct : a ≠ b) (left : r 0 = a) (right : r 3 = b) (len : r 1 = word n)
    (positive : 0 < n) (size : n < 64) (lhs : Loads p a n) (rhs : Loads p b n)
    (link : UserSpan p.readable (r 4) 8) (user : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    Returns p ⟨btcdAMD64MemEqualBase, r, f, m, fs⟩ (EqualExit m r fs a b n) := by
  by_cases short : n < 8
  swap
  · have full := Nat.le_of_not_lt short
    unfold Loads at lhs rhs
    rw [ite_eq_right short] at lhs rhs
    exact smallMemEqual mapped ex body exec distinct left right len positive size
      (fun lt => absurd lt short) (by rwa [max_eq_right full]) (by rwa [max_eq_right full]) link
      user
  obtain ⟨_, v, path, pc, top, bp, g, tls, lo, hi, heap, x, y, width⟩ :=
    smallStart (fs := fs) (f := f) mapped ex body exec distinct left right len size
  have run : RunToRet (some p) v (EqualExit m v.regs v.fsBase a b n) := by
    rw [← heap] at body user ⊢
    rw [← top] at link user
    have ret := short_equal (f := v.flags) (fs := v.fsBase) body exec x y width positive short
      lhs rhs link user
    rw [ite_eq_left short] at pc
    rw [← pc] at ret
    exact ret
  obtain ⟨before, t, last, decoded, step, ret⟩ := run
  refine ⟨before, t, path.trans last, decoded, step, ?_⟩
  unfold EqualExit at *
  rw [top, bp, g, tls, lo, hi] at ret
  exact ret

end BtcLean.Impl.ISA.X86.Execute
