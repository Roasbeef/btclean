import BtcLean.Impl.ISA.RV64.KeyPathEnter
import BtcLean.Impl.ISA.RV64.TaprootSpendRun

/-!
  # verifyWitnessProgram fills the Taproot data of the engine on RV64

  The function initializes the new object and stores it in the engine. The
  write barrier is off. If the last of two or more items is an annex, then the
  object also gets the annex.

  Checked claims:
  * After these blocks the engine holds the object. Only the object and one
    field of the engine changed.
  * With one item left, the function calls verifyTaprootKeySpend with the
    program, the signature and the transaction data of the engine.
  * After a nil error the function marks the object and returns nil. After
    another error it returns this error.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot (spend)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {n : Nat}
  {sp vm o wit data len cap x link : Word}

/-- The memory after the function stored the new object in the engine. -/
def opened (m : Memory) (vm o x : Word) : Memory :=
  storeLE 8 (storeLE 4 (storeLE 4 m (o + 24#64) (-1)) (o + 60#64) x) (vm + 424#64) o

/-- The memory after the function stored the annex in the object. -/
def annexStored (m : Memory) (o data len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (o + 8#64) len) (o + 16#64) cap) o data

/-- The function initializes the object and stores it in the engine. -/
theorem openRun (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (safeNew : DisjointRead o 72 verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (new : Span p.writable o 72) (newAligned : o.toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (away : DisjointRead o 72 btcdRV64Barrier 4) (apart : DisjointRead o 72 sp 424)
    (top : r 2 = sp) (reply : r 10 = o) (saved : readLE m (sp + 392) 8 = vm) :
    CheckedArrives p ⟨verify + 1922, r, m⟩ fun t => ∃ x,
      t.pc = verify + 1974 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
        t.mem = opened m vm o x ∧ x &&& 0xffffffff = readLE m (sp + 148) 4 := by
  have kept {a y : Word} {n : Nat} (off : Nat) (fits : off + 4 ≤ 72) (m' : Memory) (v : Word)
      (gap : DisjointRead o 72 a n) (old : readLE m' a n = y) :
      readLE (storeLE 4 m' (o + BitVec.ofNat 64 off) v) a n = y :=
    ((gap.storeField off 4 fits).read_store _ _).trans old
  have i1 := mapped.afterStore 4 (-1) (safeNew.storeField 24 4 (by decide))
  have slot392 := apart.field 392 8 (by decide)
  have slot148 := apart.field 148 4 (by decide)
  simp only [BitVec.ofNat_eq_ofNat] at saved i1 slot392
  rv_window mapped ex
  simp only [reply, BitVec.ofNat_eq_ofNat]
  refine ⟨Spend.rvSlot new newAligned (by decide) (by decide) (by decide), ?_⟩
  rv_window i1 ex
  simp only [top, reply, BitVec.ofNat_eq_ofNat]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot new newAligned (by decide) (by decide) (by decide), ?_⟩
  rw [show readLE (storeLE 4 m (o + 24#64) (-1#64)) (sp + 148#64) 4 = readLE m (sp + 148#64) 4 from
    (slot148.storeField 24 4 (by decide)).read_store _ _]
  have low : BitVec.signExtend 64 (BitVec.truncate 32 (readLE m (sp + 148#64) 4)) &&&
      0xffffffff = readLE m (sp + 148#64) 4 := by
    simp only [readLE]
    bv_decide
  generalize BitVec.signExtend 64 _ = x at low ⊢
  have i2 := i1.afterStore 4 x (safeNew.storeField 60 4 (by decide))
  have quiet := kept 60 (by decide) _ x away (kept 24 (by decide) m (-1) away off)
  have again := kept 60 (by decide) _ x slot392 (kept 24 (by decide) m (-1) slot392 saved)
  simp only [BitVec.ofNat_eq_ofNat] at i2 quiet again
  rv_window i2 ex
  refine ⟨flag, ?_⟩
  change CheckedArrives p ⟨if (readLE _ btcdRV64Barrier 4 != 0) = true then _ else _, _, _⟩ _
  rw [quiet, ite_eq_right (by decide)]
  rv_window i2 ex
  simp only [top, BitVec.ofNat_eq_ofNat, again]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  rv_window i2 ex
  simp only [reply]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, x, rfl, top, rfl, rfl, rfl, low⟩

/-- The header of the last of `n` items. -/
def lastRow (wit : Word) (n : Nat) : Word := wit + word (24 * (n - 1))

private theorem row_at (some_ : 0 < n) (x : Word) :
    word n * 24#64 + (-24#64 + (wit + x)) = lastRow wit n + x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' some_
  have e : word (j + 1) * 24#64 + -24#64 = word (24 * j) := by
    rw [word, word, BitVec.ofNat_add, BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 j = y
    rw [BitVec.add_mul, BitVec.mul_comm 24#64, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [lastRow, Nat.add_sub_cancel, ← BitVec.add_assoc, e, ← BitVec.add_assoc, BitVec.add_comm wit]

private theorem row_at_zero (some_ : 0 < n) :
    word n * 24#64 + (-24#64 + wit) = lastRow wit n := by
  have h := row_at (wit := wit) some_ 0#64
  rwa [BitVec.add_zero, BitVec.add_zero] at h

private theorem word_pred (some_ : 0 < n) : word n + -1#64 = word (n - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' some_
  rw [Nat.add_sub_cancel, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- A small number is not negative as a signed word. -/
private theorem two_le (small : n < 2 ^ 60) :
    decide ((2#64).toInt ≤ (word n).toInt) = decide (2 ≤ n) := by
  have value : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (x := word n) (by rw [value]; omega), value,
    show (2#64).toInt = 2 by decide]
  exact decide_eq_decide.mpr (by omega)

/-- A witness of one item has no annex. -/
theorem plainRun (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (engine : r 5 = vm) (list : readLE m (sp + 400) 8 = wit)
    (count : readLE m (sp + 408) 8 = 1) :
    CheckedArrives p ⟨verify + 1974, r, m⟩ fun t =>
      t.pc = verify + 2096 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
        t.regs 12 = 1 ∧ t.regs 22 = wit ∧ t.regs 7 = 24 ∧ t.mem = m := by
  simp only [BitVec.ofNat_eq_ofNat] at list count
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, count]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, list]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, top, rfl, engine, rfl, rfl, rfl, rfl⟩

/-- Without the annex tag in the last of two or more items, all items are
left. -/
theorem bareRun (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (engine : r 5 = vm) (list : readLE m (sp + 400) 8 = wit)
    (count : readLE m (sp + 408) 8 = word n) (many : 2 ≤ n ∧ n < 2 ^ 60)
    (rows : Span p.readable (lastRow wit n) 24) (rowsAligned : (lastRow wit n).toNat % 8 = 0)
    (header : readLE m (lastRow wit n) 8 = data ∧ readLE m (lastRow wit n + 8) 8 = len)
    (bare : len = 0 ∨ DataAccess p.readable data 1 ∧ readLE m data 1 ≠ 0x50) :
    CheckedArrives p ⟨verify + 1974, r, m⟩ fun t =>
      t.pc = verify + 2096 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
        t.regs 12 = word n ∧ t.regs 22 = wit ∧ t.regs 7 = 24 ∧ t.mem = m := by
  simp only [BitVec.ofNat_eq_ofNat] at list count header bare
  obtain ⟨h0, h1⟩ := header
  have pos : 0 < n := by omega
  have row (off : Word) (fits : off.toNat + 8 ≤ 24) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (lastRow wit n + off) 8 :=
    Spend.rvSlot rows rowsAligned fits (by decide) even
  have row0 := row 0 (by decide) (by decide)
  rw [show lastRow wit n + 0 = lastRow wit n from BitVec.add_zero _] at row0
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, count]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rw [two_le many.2]; simpa using many.1)]
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, list]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  simp only [row_at pos, h1]
  refine ⟨row 8 (by decide) (by decide), ?_⟩
  by_cases none : len = 0
  · rw [ite_eq_left (show (len == 0#64) = true from beq_iff_eq.mpr none)]
    rv_until mapped ex 2096
    exact ⟨_, .refl, rfl, top, rfl, engine, rfl, rfl, rfl, rfl⟩
  obtain ⟨first, tag⟩ := bare.resolve_left none
  rw [ite_eq_right (show ¬(len == 0#64) = true from fun h => none (beq_iff_eq.mp h))]
  rv_window mapped ex
  simp only [row_at_zero pos, h0]
  refine ⟨row0, first, ?_⟩
  rw [ite_eq_left (show (80 != readLE m data 1) = true from bne_iff_ne.mpr tag.symm)]
  rv_window mapped ex
  exact ⟨_, .refl, rfl, top, rfl, engine, rfl, rfl, rfl, rfl⟩

/-- The function stores the annex, which is the last of the items, in the
object. -/
theorem annexRun (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (safeNew : DisjointRead o 72 verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (new : Span p.writable o 72) (newAligned : o.toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (away : DisjointRead o 72 btcdRV64Barrier 4)
    (top : r 2 = sp) (engine : r 5 = vm) (held : readLE m (vm + 424) 8 = o)
    (list : readLE m (sp + 400) 8 = wit) (count : readLE m (sp + 408) 8 = word n)
    (many : 2 ≤ n ∧ n < 2 ^ 60) (rows : Span p.readable (lastRow wit n) 24)
    (rowsAligned : (lastRow wit n).toNat % 8 = 0)
    (header : readLE m (lastRow wit n) 8 = data ∧ readLE m (lastRow wit n + 8) 8 = len ∧
      readLE m (lastRow wit n + 16) 8 = cap) (some_ : len ≠ 0)
    (first : DataAccess p.readable data 1) (tag : readLE m data 1 = 0x50) :
    CheckedArrives p ⟨verify + 1974, r, m⟩ fun t =>
      t.pc = verify + 2096 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
        t.regs 12 = word (n - 1) ∧ t.regs 22 = wit ∧ t.regs 7 = 24 ∧
        t.mem = annexStored m o data len cap := by
  simp only [BitVec.ofNat_eq_ofNat] at list count held header tag
  obtain ⟨h0, h1, h2⟩ := header
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, count]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rw [two_le many.2]; simpa using many.1)]
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, list]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  have pos : 0 < n := by omega
  have row (off : Word) (fits : off.toNat + 8 ≤ 24) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (lastRow wit n + off) 8 :=
    Spend.rvSlot rows rowsAligned fits (by decide) even
  have row0 := row 0 (by decide) (by decide)
  rw [show lastRow wit n + 0 = lastRow wit n from BitVec.add_zero _] at row0
  have kept {a y : Word} {n : Nat} (off : Nat) (fits : off + 8 ≤ 72) (m' : Memory) (v : Word)
      (gap : DisjointRead o 72 a n) (old : readLE m' a n = y) :
      readLE (storeLE 8 m' (o + BitVec.ofNat 64 off) v) a n = y :=
    ((gap.storeField off 8 fits).read_store _ _).trans old
  have i1 := mapped.afterStore 8 len (safeNew.storeField 8 8 (by decide))
  have i2 := i1.afterStore 8 cap (safeNew.storeField 16 8 (by decide))
  have quiet := kept 16 (by decide) _ cap away (kept 8 (by decide) m len away off)
  simp only [BitVec.ofNat_eq_ofNat] at i1 i2 quiet
  simp only [row_at pos, h1]
  refine ⟨row 8 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  rv_window mapped ex
  simp only [row_at_zero pos, h0, tag]
  refine ⟨row0, first, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  simp only [engine, BitVec.ofNat_eq_ofNat, held, h2]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    row 16 (by decide) (by decide),
    Spend.rvSlot new newAligned (by decide) (by decide) (by decide), ?_⟩
  rv_window i1 ex
  refine ⟨Spend.rvSlot new newAligned (by decide) (by decide) (by decide), ?_⟩
  rv_window i2 ex
  refine ⟨flag, ?_⟩
  change CheckedArrives p ⟨if (readLE _ btcdRV64Barrier 4 == 0) = true then _ else _, _, _⟩ _
  rw [quiet, ite_eq_left (by decide)]
  rv_window i2 ex
  have o0 : DataAccess p.writable o 8 := by
    have h := Spend.rvSlot (off := 0) (n := 8) new newAligned (by decide) (by decide) (by decide)
    rwa [show o + 0 = o from BitVec.add_zero _] at h
  have safe0 : DisjointRead o 8 verify btcdRV64VerifyWitnessProgram.size := by
    have h := safeNew.storeField 0 8 (by decide)
    rwa [show o + BitVec.ofNat 64 0 = o from BitVec.add_zero _] at h
  have i3 := i2.afterStore 8 data safe0
  refine ⟨o0, ?_⟩
  rv_window i3 ex
  exact ⟨_, .refl, rfl, top, rfl, engine, word_pred pos,
    rfl, rfl, rfl⟩

/-- With one item left the function calls verifyTaprootKeySpend. -/
theorem callRun (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (rows : Span p.readable wit 24) (rowsAligned : wit.toNat % 8 = 0)
    (engine : r 5 = vm) (left : r 12 = 1) (list : r 22 = wit) :
    CheckedArrives p ⟨verify + 2096, r, m⟩ fun t =>
      t.pc = spend ∧ t.regs 1 = verify + 2972 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = readLE m (vm + 392) 8 ∧ t.regs 11 = readLE m (vm + 400) 8 ∧
        t.regs 12 = readLE m (vm + 408) 8 ∧ t.regs 13 = readLE m wit 8 ∧
        t.regs 14 = readLE m (wit + 8) 8 ∧ t.regs 15 = readLE m (wit + 16) 8 ∧
        t.regs 16 = vm + 8 ∧ t.regs 17 = readLE m (vm + 72) 8 ∧
        t.regs 8 = readLE m (vm + 104) 8 ∧ t.regs 9 = readLE m (vm + 112) 8 ∧
        t.regs 19 = readLE m (vm + 96) 8 ∧ t.regs 20 = readLE m (vm + 88) 8 ∧ t.mem = m := by
  have acc (off : Word) (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (vm + off) 8 := Spend.rvSlot read align fits (by decide) even
  have row (off : Word) (fits : off.toNat + 8 ≤ 24) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (wit + off) 8 :=
    Spend.rvSlot rows rowsAligned fits (by decide) even
  have row0 : DataAccess p.readable wit 8 := by
    have h := row 0 (by decide) (by decide)
    rwa [show wit + 0 = wit from BitVec.add_zero _] at h
  rv_window mapped ex
  simp only [left]
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  simp only [engine, list]
  refine ⟨row 8 (by decide) (by decide), row 16 (by decide) (by decide), row0,
    acc 392 (by decide) (by decide), acc 400 (by decide) (by decide),
    acc 408 (by decide) (by decide), acc 72 (by decide) (by decide),
    acc 104 (by decide) (by decide), acc 112 (by decide) (by decide),
    acc 120 (by decide) (by decide), acc 96 (by decide) (by decide),
    acc 88 (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-- After a nil error the function marks the object and returns nil. -/
theorem acceptRun (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (safeNew : DisjointRead o 72 verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (new : Span p.writable o 72) (newAligned : o.toNat % 8 = 0) (apart : DisjointRead o 72 sp 424)
    (top : r 2 = sp) (nil : r 10 = 0) (saved : readLE m (sp + 392) 8 = vm)
    (held : readLE m (vm + 424) 8 = o) (back : readLE m sp 8 = link)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨verify + 2972, r, m⟩ fun t =>
      t.pc = link ∧ t.regs 2 = sp + 384 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
        t.mem = storeLE 1 m (o + 64) 1 := by
  have gap := apart.field 0 8 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at saved held gap
  have base : DataAccess p.readable sp 8 := by
    have h := Spend.rvSlot (off := 0) (n := 8) frame aligned (by decide) (by decide) (by decide)
    rwa [show sp + 0 = sp from BitVec.add_zero _] at h
  have i1 := mapped.afterStore 1 1 (safeNew.storeField 64 1 (by decide))
  have again : readLE (storeLE 1 m (o + 64#64) 1) sp 8 = link :=
    ((gap.storeField 64 1 (by decide)).read_store _ _).trans back
  simp only [BitVec.ofNat_eq_ofNat] at i1 again
  rv_window mapped ex
  simp only [nil]
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, saved, held]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot new newAligned (by decide) (by decide) (by decide), ?_⟩
  rv_window i1 ex
  simp only [top, again]
  exact ⟨base, even, by simp⟩

/-- The function returns an error of the key spend. -/
theorem rejectRun (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (error : r 10 ≠ 0) (back : readLE m sp 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨verify + 2972, r, m⟩ fun t =>
      t.pc = link ∧ t.regs 2 = sp + 384 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.regs 11 = r 11 ∧ t.mem = m := by
  have base : DataAccess p.readable sp 8 := by
    have h := Spend.rvSlot (off := 0) (n := 8) frame aligned (by decide) (by decide) (by decide)
    rwa [show sp + 0 = sp from BitVec.add_zero _] at h
  rv_window mapped ex
  rw [ite_eq_right (by simpa using error)]
  rv_window mapped ex
  simp only [top, back]
  exact ⟨base, even, by simp⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
