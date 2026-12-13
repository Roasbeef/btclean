import BtcLean.Impl.ISA.RV64.ExecuteStep

/-!
  # Reusing the RV64 constructor's stack

  The caller invokes Execute with the same SP. At its deepest point
  before the tokenizer call, Step has reached 96 bytes below the old
  constructor frame. The tokenizer saves its link another 104 bytes
  down. Both regions were available to the constructor's parser.

  Checked claims:
  * The constructor and parser permissions cover the first Step frame.
  * A protected range clear of both frames remains clear of Step and
    the nested tokenizer's link.
  * The parser's stack guard suffices for all three execution entries.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.NewEngine (child child_top Clear)
open BtcLean.Impl.ISA.SpendImages

variable {old a : Word} {n : Nat} {allow : Word → Prop}

/-- The new Step frame is 128 bytes above the old parser frame. -/
def base (old : Word) : Word := child old + 128

/-- The wrapper, loop and Step together use exactly 296 bytes below
the original caller's stack pointer. -/
theorem caller (old : Word) : base old + 296 = old + 200 := by
  unfold base
  rw [BitVec.add_assoc]
  exact (BitVec.add_assoc (child old) 224 200).symm.trans
    (congrArg (· + 200) (child_top old))

/-- The nested tokenizer saves its return address at offset 24 of
the earlier parser frame. -/
theorem nextSlot (old : Word) : Next.frame (base old) = child old + 24 := by
  unfold Next.frame base
  rw [BitVec.add_assoc]
  rfl

private theorem upper {i : Nat} (ge : 96 ≤ i) :
    base old + BitVec.ofNat 64 i = old + BitVec.ofNat 64 (i - 96) := by
  have eq : base old + 96 = old := by
    unfold base
    rw [BitVec.add_assoc]
    exact child_top old
  conv => rhs; lhs; rw [← eq]
  rw [BitVec.add_assoc]
  apply congrArg (fun x => base old + x)
  change BitVec.ofNat 64 i = BitVec.ofNat 64 96 + _
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le ge]

/-- The Step frame starts 96 bytes below the old frame without
wrapping the stack address. -/
theorem base_nat (low : Span allow (child old) 248) :
    (base old).toNat + 96 = old.toNat := by
  have bound := low.1
  have eq := congrArg BitVec.toNat (child_top old)
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
    change (child old).toNat + 224 < 2 ^ 64
    omega)] at eq
  unfold base
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
    change (child old).toNat + 128 < 2 ^ 64
    omega)]
  change (child old).toNat + 128 + 96 = old.toNat
  rw [Nat.add_assoc]
  exact eq

/-- All Step frame accesses fit inside the two previously checked
stack regions. -/
theorem region (low : Span allow (child old) 248) (high : Span allow old 296) :
    Span allow (base old) 296 := by
  constructor
  · have := high.1
    have := base_nat low
    omega
  intro i hi
  by_cases ge : 96 ≤ i
  · rw [upper ge]
    exact high.2 _ (by omega)
  exact (low.field 128 96 (by decide)).2 i (by omega)

/-- The Step frame is word aligned whenever the parser frame is. -/
theorem aligned (low : Span allow (child old) 248) (align : (child old).toNat % 8 = 0) :
    (base old).toNat % 8 = 0 :=
  (Spend.rvSlot (off := 128) (n := 8) low align (by decide) (by decide) (by decide)).1

/-- Avoiding the parser and constructor frames avoids both the shared
execution frame and the tokenizer's saved link. -/
theorem separate (clear : Clear old a n) :
    DisjointRead (base old) 296 a n ∧ Apart (Next.frame (base old)) a n := by
  refine ⟨DisjointRead.flip ?_, ?_⟩
  · intro i hi
    by_cases ge : 96 ≤ i
    · rw [upper ge]
      exact clear.1.flip _ (by omega)
    exact (clear.2.1.storeField 128 96 (by decide)).flip i (by omega)
  rw [nextSlot]
  exact clear.2.1.storeField 24 8 (by decide)

/-- The previous parser's stack check ensures sufficient room for
the wrapper, the loop, Step and the first tokenizer call. -/
theorem enough {guard : Word} (low : Span allow (child old) 248)
    (high : Span allow old 296) (room : guard.toNat < (child old).toNat) :
    guard.toNat < (base old + 280).toNat ∧ guard.toNat < (base old + 128).toNat ∧
      guard.toNat < (base old).toNat := by
  have fit := (region low high).1
  have past : (child old).toNat < (base old).toNat := by
    have bound := low.1
    unfold base
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
      change (child old).toNat + 128 < 2 ^ 64
      omega)]
    exact Nat.lt_add_of_pos_right (by decide)
  refine ⟨?_, ?_, room.trans past⟩
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
      change (base old).toNat + 280 < 2 ^ 64
      omega)]
    exact lt_of_lt_of_le (room.trans past) (Nat.le_add_right ..)
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
    change (base old).toNat + 128 < 2 ^ 64
    omega)]
  exact lt_of_lt_of_le (room.trans past) (Nat.le_add_right ..)

end BtcLean.Impl.ISA.RV64.Execute
