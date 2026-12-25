import BtcLean.Impl.ISA.RV64.KeyPathFill
import BtcLean.Impl.ISA.X86.KeyPathEnter

/-!
  # verifyWitnessProgram fills the Taproot data of the engine on x86-64

  The function initializes the new object and stores it in the engine. The
  write barrier is off. If the last of two or more witness items is an annex,
  then the object also gets the annex. The stores are the same as on RV64.

  Checked claims:
  * After these blocks the engine holds the object. Only the object and one
    field of the engine changed.
  * After a nil error the function marks the object and returns nil. After
    another error it returns this error.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (opened annexStored lastRow)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Taproot (zeroAdd addZero)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {sp vm o wit data len cap x link : Word} {n : Nat}

/-- The function initializes the object with the saved budget and stores it in the
engine. -/
theorem openRun (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size)
    (safeNew : DisjointRead o 72 verify btcdAMD64VerifyWitnessProgram.size)
    (frame : UserSpan p.readable sp 424) (write : UserSpan p.writable vm 440)
    (new : UserSpan p.writable o 72) (flag : UserSpan p.readable btcdAMD64Barrier 4)
    (off : readLE m btcdAMD64Barrier 4 = 0) (away : DisjointRead o 72 btcdAMD64Barrier 4)
    (apart : DisjointRead o 72 sp 424) (top : r 4 = sp) (reply : r 0 = o)
    (saved : readLE m (sp + 392) 8 = vm) :
    CheckedArrives p ⟨verify + 2565, r, f, m, fs⟩ fun t =>
      t.pc = verify + 2635 ∧ Keeps t.regs r ∧ t.regs 9 = vm ∧
        t.mem = opened m vm o
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE m (sp + 140) 4))) := by
  have kept {a y : Word} {n : Nat} (off : Nat) (fits : off + 4 ≤ 72) (m' : Memory) (v : Word)
      (gap : DisjointRead o 72 a n) (old : readLE m' a n = y) :
      readLE (storeLE 4 m' (o + BitVec.ofNat 64 off) v) a n = y :=
    ((gap.storeField off 4 fits).read_store _ _).trans old
  have slot392 := apart.field 392 8 (by decide)
  simp only [BitVec.ofNat_eq_ofNat] at saved slot392
  have i1 := mapped.afterStore 4 (-1) (safeNew.storeField 24 4 (by decide))
  simp only [BitVec.ofNat_eq_ofNat] at i1
  x86_block mapped
  simp only [zeroAdd, reply]
  refine ⟨new.field 24 4 (by decide), ?_⟩
  x86_block i1
  simp only [zeroAdd, reply, top]
  refine ⟨frame.field 140 4 (by decide), new.field 60 4 (by decide), ?_⟩
  rw [show readLE (storeLE 4 m (o + 24#64) (-1#64)) (sp + 140) 4 = readLE m (sp + 140) 4 from
    kept 24 (by decide) m (-1) (apart.field 140 4 (by decide)) rfl]
  generalize BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE m (sp + 140) 4)) = x
  have i2 := i1.afterStore 4 x (safeNew.storeField 60 4 (by decide))
  have quiet := kept 60 (by decide) _ x away (kept 24 (by decide) m (-1) away off)
  have again := kept 60 (by decide) _ x slot392 (kept 24 (by decide) m (-1) slot392 saved)
  simp only [BitVec.ofNat_eq_ofNat] at i2 quiet again ⊢
  x86_block i2
  rw [show verify + (2582#64 + (7#64 + 8699539)) = btcdAMD64Barrier by decide, quiet]
  refine ⟨flag, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block i2
  simp only [zeroAdd, top]
  simp only [BitVec.ofNat_eq_ofNat, again]
  refine ⟨frame.field 392 8 (by decide), ?_⟩
  x86_block i2 2635
  simp only [zeroAdd, reply]
  exact ⟨write.field 424 8 (by decide), by dsimp only; decide, _, .refl,
    by change _ + _ = _; decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The offset of a field in the last header. -/
private theorem row_at (some_ : 0 < n) (x y : Word) (back : x = -24 + y) :
    (word n + (word n <<< 1 + 0#64)) <<< 3 + x = word (24 * (n - 1)) + y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' some_
  subst back
  rw [Nat.add_sub_cancel, word, word, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 j = z
  -- The solver of `bv_decide` takes too long for the product by 24.
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 1 = 2 by decide, show BitVec.twoPow 64 3 = 8 by decide,
    show (0#64 : Word) = 0 from rfl, show BitVec.ofNat 64 1 = 1 from rfl,
    show BitVec.ofNat 64 24 = 24 from rfl]
  ring

/-- The function subtracts one from the number of items. -/
private theorem word_pred (some_ : 0 < n) : 0 + (word n + (0 + -1)) = word (n - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' some_
  rw [Nat.add_sub_cancel, word, word, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 j = z
  bv_decide

/-- A small number is not negative as a signed word. -/
private theorem two_le (small : n < 2 ^ 60) :
    decide ((2#64).toInt ≤ (word n).toInt) = decide (2 ≤ n) := by
  have value : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (x := word n) (by rw [value]; omega), value,
    show (2#64).toInt = 2 by decide]
  exact decide_eq_decide.mpr (by omega)

/-- The comparison of two bytes shifts them to the top of a word. -/
private theorem byte_other {a : Word} (tag : readLE m a 1 ≠ 80) :
    (!readLE m a 1 <<< 56 == BitVec.zeroExtend 64 (80 : BitVec 8) <<< 56) = true := by
  have wide : readLE m a 1 = (m a).zeroExtend 64 := by simp [readLE]
  rw [wide] at tag ⊢
  generalize m a = b at tag ⊢
  bv_decide

/-- A witness of one item has no annex. -/
theorem plainRun (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size)
    (frame : UserSpan p.readable sp 424) (top : r 4 = sp) (engine : r 9 = vm)
    (list : readLE m (sp + 400) 8 = wit) (count : readLE m (sp + 408) 8 = 1) :
    CheckedArrives p ⟨verify + 2635, r, f, m, fs⟩ fun t =>
      t.pc = verify + 2757 ∧ Keeps t.regs r ∧ t.regs 9 = vm ∧ t.regs 1 = 1 ∧ t.regs 13 = wit ∧
        t.mem = m := by
  simp only [BitVec.ofNat_eq_ofNat] at list count
  x86_block mapped
  simp only [zeroAdd, top]
  simp only [BitVec.ofNat_eq_ofNat, count]
  refine ⟨frame.field 408 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top]
  simp only [BitVec.ofNat_eq_ofNat, list]
  refine ⟨frame.field 400 8 (by decide), ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, by change _ + _ = _; decide, ⟨rfl, rfl, rfl, rfl⟩,
    engine, rfl, rfl, rfl⟩

/-- Without the annex tag in the last of two or more items, all items are
left. -/
theorem bareRun (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size)
    (frame : UserSpan p.readable sp 424) (top : r 4 = sp) (engine : r 9 = vm)
    (list : readLE m (sp + 400) 8 = wit) (count : readLE m (sp + 408) 8 = word n)
    (many : 2 ≤ n ∧ n < 2 ^ 60) (rows : UserSpan p.readable (lastRow wit n) 24)
    (header : readLE m (lastRow wit n) 8 = data ∧ readLE m (lastRow wit n + 8) 8 = len)
    (bare : len = 0 ∨ UserSpan p.readable data 1 ∧ readLE m data 1 ≠ 0x50) :
    CheckedArrives p ⟨verify + 2635, r, f, m, fs⟩ fun t =>
      t.pc = verify + 2757 ∧ Keeps t.regs r ∧ t.regs 9 = vm ∧ t.regs 1 = word n ∧
        t.regs 13 = wit ∧ t.mem = m := by
  have pos : 0 < n := by omega
  have field (off : Nat) (fits : off + 8 ≤ 24) := rows.field off 8 fits
  have f0 := field 0 (by decide)
  have f1 := field 8 (by decide)
  have f2 := field 16 (by decide)
  simp only [BitVec.ofNat_eq_ofNat] at list count
  simp only [BitVec.ofNat_eq_ofNat, lastRow, BitVec.add_assoc] at header f1 f2
  simp only [lastRow, BitVec.add_zero] at f0
  obtain ⟨h0, h1⟩ := header
  x86_block mapped
  simp only [zeroAdd, top]
  simp only [BitVec.ofNat_eq_ofNat, count]
  refine ⟨frame.field 408 8 (by decide), ?_⟩
  rw [ite_eq_left (by rw [two_le many.2]; simpa using many.1)]
  x86_block mapped
  simp only [zeroAdd, top]
  simp only [BitVec.ofNat_eq_ofNat, list]
  rw [row_at pos (-16#64) 8#64 (by decide), row_at pos (-8#64) 16#64 (by decide),
    row_at pos (-24#64) 0#64 (by decide), BitVec.add_zero, h0, h1]
  refine ⟨frame.field 400 8 (by decide), f1, f2, f0, ?_⟩
  by_cases none : len = 0
  · rw [ite_eq_left (by simpa using none)]
    x86_block mapped 2757
    exact ⟨by dsimp only; decide, _, .refl, by change _ + _ = _; decide, ⟨rfl, rfl, rfl, rfl⟩,
      engine, rfl, rfl, rfl⟩
  obtain ⟨first, tag⟩ := bare.resolve_left none
  rw [ite_eq_right (by simpa using none)]
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨first, ?_⟩
  rw [ite_eq_left (byte_other tag)]
  x86_block mapped
  exact ⟨by dsimp only; decide, _, .refl, by change _ + _ = _; decide, ⟨rfl, rfl, rfl, rfl⟩,
    engine, rfl, rfl, rfl⟩

/-- The function stores the annex, which is the last of the items, in the
object. -/
theorem annexRun (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size)
    (safeNew : DisjointRead o 72 verify btcdAMD64VerifyWitnessProgram.size)
    (frame : UserSpan p.readable sp 424) (read : UserSpan p.readable vm 440)
    (new : UserSpan p.writable o 72) (flag : UserSpan p.readable btcdAMD64Barrier 4)
    (off : readLE m btcdAMD64Barrier 4 = 0) (away : DisjointRead o 72 btcdAMD64Barrier 4)
    (top : r 4 = sp) (engine : r 9 = vm) (held : readLE m (vm + 424) 8 = o)
    (list : readLE m (sp + 400) 8 = wit) (count : readLE m (sp + 408) 8 = word n)
    (many : 2 ≤ n ∧ n < 2 ^ 60) (rows : UserSpan p.readable (lastRow wit n) 24)
    (header : readLE m (lastRow wit n) 8 = data ∧ readLE m (lastRow wit n + 8) 8 = len ∧
      readLE m (lastRow wit n + 16) 8 = cap) (some_ : len ≠ 0)
    (first : UserSpan p.readable data 1) (tag : readLE m data 1 = 0x50) :
    CheckedArrives p ⟨verify + 2635, r, f, m, fs⟩ fun t =>
      t.pc = verify + 2757 ∧ Keeps t.regs r ∧ t.regs 9 = vm ∧ t.regs 1 = word (n - 1) ∧
        t.regs 13 = wit ∧ t.mem = annexStored m o data len cap := by
  have pos : 0 < n := by omega
  have field (off : Nat) (fits : off + 8 ≤ 24) := rows.field off 8 fits
  have f0 := field 0 (by decide)
  have f1 := field 8 (by decide)
  have f2 := field 16 (by decide)
  simp only [BitVec.ofNat_eq_ofNat] at list count held tag
  simp only [BitVec.ofNat_eq_ofNat, lastRow, BitVec.add_assoc] at header f1 f2
  simp only [lastRow, BitVec.add_zero] at f0
  obtain ⟨h0, h1, h2⟩ := header
  have kept {a y : Word} {n : Nat} (off : Nat) (fits : off + 8 ≤ 72) (m' : Memory) (v : Word)
      (gap : DisjointRead o 72 a n) (old : readLE m' a n = y) :
      readLE (storeLE 8 m' (o + BitVec.ofNat 64 off) v) a n = y :=
    ((gap.storeField off 8 fits).read_store _ _).trans old
  have i1 := mapped.afterStore 8 len (safeNew.storeField 8 8 (by decide))
  have i2 := i1.afterStore 8 cap (safeNew.storeField 16 8 (by decide))
  have quiet := kept 16 (by decide) _ cap away (kept 8 (by decide) m len away off)
  simp only [BitVec.ofNat_eq_ofNat] at i1 i2 quiet
  x86_block mapped
  simp only [zeroAdd, top]
  simp only [BitVec.ofNat_eq_ofNat, count]
  refine ⟨frame.field 408 8 (by decide), ?_⟩
  rw [ite_eq_left (by rw [two_le many.2]; simpa using many.1)]
  x86_block mapped
  simp only [zeroAdd, top]
  simp only [BitVec.ofNat_eq_ofNat, list]
  rw [row_at pos (-16#64) 8#64 (by decide), row_at pos (-8#64) 16#64 (by decide),
    row_at pos (-24#64) 0#64 (by decide), BitVec.add_zero, h0, h1, h2]
  refine ⟨frame.field 400 8 (by decide), f1, f2, f0, ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  x86_block mapped
  simp only [zeroAdd, addZero]
  simp only [BitVec.ofNat_eq_ofNat, tag]
  refine ⟨first, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, engine]
  simp only [BitVec.ofNat_eq_ofNat, held]
  refine ⟨read.field 424 8 (by decide), new.field 8 8 (by decide), ?_⟩
  x86_block i1
  simp only [zeroAdd]
  refine ⟨new.field 16 8 (by decide), ?_⟩
  x86_block i2
  rw [show verify + (2716#64 + (7#64 + 8699405)) = btcdAMD64Barrier by decide]
  rw [quiet]
  refine ⟨flag, ?_⟩
  rw [ite_eq_left (by decide)]
  have i3 := i2.afterStore 8 data (safeNew.storeField 0 8 (by decide))
  have o0 := new.field 0 8 (by decide)
  rw [show o + BitVec.ofNat 64 0 = o from BitVec.add_zero _] at i3 o0
  x86_block i2
  simp only [zeroAdd, addZero]
  refine ⟨o0, ?_⟩
  x86_block i3
  exact ⟨by dsimp only; decide, _, .refl, by change _ + _ = _; decide, ⟨rfl, rfl, rfl, rfl⟩,
    engine, word_pred pos, rfl, rfl⟩

/-- One item without the annex is a spend by the output key. -/
theorem oneRun (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size) (one : r 1 = 1) :
    CheckedArrives p ⟨verify + 2757, r, f, m, fs⟩ fun t =>
      t.pc = verify + 3814 ∧ Keeps t.regs r ∧ t.regs 9 = r 9 ∧ t.regs 13 = r 13 ∧ t.mem = m := by
  x86_block mapped
  rw [ite_eq_left (by simp [one])]
  exact ⟨by dsimp only; decide, _, .refl, by change _ + _ = _; decide, ⟨rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl⟩

/-- After a nil error the function marks the object and returns nil. -/
theorem acceptRun (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size)
    (safeNew : DisjointRead o 72 verify btcdAMD64VerifyWitnessProgram.size)
    (frame : UserSpan p.readable sp 424) (read : UserSpan p.readable vm 440)
    (new : UserSpan p.writable o 72) (apart : DisjointRead o 72 sp 424)
    (top : r 4 = sp) (nil : r 0 = 0) (saved : readLE m (sp + 392) 8 = vm)
    (held : readLE m (vm + 424) 8 = o) (back : readLE m (sp + 384) 8 = link)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p ⟨verify + 3902, r, f, m, fs⟩ fun t =>
      t.pc = link ∧ t.regs 4 = sp + 392 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧
        t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧ t.mem = storeLE 1 m (o + 64) 1 := by
  have gap := apart.field 384 8 (by decide)
  simp only [BitVec.ofNat_eq_ofNat] at saved held gap back
  have i1 := mapped.afterStore 1 1 (safeNew.storeField 64 1 (by decide))
  have again : readLE (storeLE 1 m (o + 64#64) 1) (sp + 384#64) 8 = link :=
    ((gap.storeField 64 1 (by decide)).read_store _ _).trans back
  simp only [BitVec.ofNat_eq_ofNat] at i1 again
  x86_block mapped
  rw [ite_eq_left (by simp [nil])]
  x86_block mapped
  simp only [zeroAdd, top]
  simp only [BitVec.ofNat_eq_ofNat, saved, held]
  refine ⟨frame.field 392 8 (by decide), read.field 424 8 (by decide),
    new.field 64 1 (by decide), ?_⟩
  x86_block i1
  simp only [top]
  simp only [show (376 + 8 : Word) = 384#64 by decide, again,
    show (376 + (8 + 8) : Word) = 392#64 by decide]
  exact ⟨frame.field 376 8 (by decide), frame.field 384 8 (by decide), canonical, trivial, trivial⟩

/-- The function returns an error of the key spend. -/
theorem rejectRun (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size)
    (frame : UserSpan p.readable sp 424) (top : r 4 = sp) (error : r 0 ≠ 0)
    (back : readLE m (sp + 384) 8 = link) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p ⟨verify + 3902, r, f, m, fs⟩ fun t =>
      t.pc = link ∧ t.regs 4 = sp + 392 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧
        t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.mem = m := by
  x86_block mapped
  rw [ite_eq_right (by simpa using error)]
  x86_block mapped
  simp only [top]
  simp only [show (376 + 8 : Word) = 384 by decide, back,
    show (376 + (8 + 8) : Word) = 392 by decide]
  exact ⟨frame.field 376 8 (by decide), frame.field 384 8 (by decide), canonical, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
