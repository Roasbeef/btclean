import BtcLean.Impl.ISA.X86.EvalPubKeyShortCopy
import BtcLean.Impl.ISA.X86.EvalPubKeyByteMasks

/-!
  # The x86-64 short DER INTEGER copy choice

  The caller has excluded empty fields. When the length is below
  eight the next measured instruction masks its low byte.

  Checked claims:
  * The branch at each field tests the four-byte bit of the measured length.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data : Word} {off n : Nat} {first : Bool}

/-- The high bit of the three-bit length selects a pair of
four-byte stores. The lower arm starts with a single byte. -/
def narrowAt (first : Bool) (n : Nat) : Word :=
  if 4 ≤ n then (if first then 1030 else 1049) else if first then 732 else 830

/-- Both small copies preserve the nonvolatile registers and
the other INTEGER's outstanding cursor or offset. -/
def NarrowKept (first : Bool) (old r : Nat → Word) : Prop :=
  r 4 = old 4 ∧ r 5 = old 5 ∧ r 12 = old 12 ∧
  r 13 = old 13 ∧ r 14 = old 14 ∧ r 15 = old 15 ∧
  (if first then r 6 = old 6 ∧ r 7 = old 7 else r 1 = old 1)

/-- The significant source and right-aligned destination are
already in registers when the copy arm is selected. -/
def NarrowArgs (first : Bool) (r : Nat → Word) (src dst : Word) (n : Nat) : Prop :=
  r 0 = word n ∧ r (scanStart first) = src ∧ r (if first then 8 else 2) = dst

/-- For widths below eight the measured mask selects the two
four-byte stores exactly when the significant length reaches four. -/
theorem narrowStart (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (start : r (scanStart first) = word off)
    (count : r (scanCount first) = word n) (dst : r 13 = sp)
    (lo : 0 < n) (hi : n < 8) :
    CheckedArrives p ⟨base + copySite first, r, f, m, fs⟩ (fun t =>
      t.pc = base + narrowAt first n ∧ t.mem = m ∧ t.fsBase = fs ∧
      NarrowArgs first t.regs (data + word off) (slotBase first sp + word (32 - n)) n ∧
      NarrowKept first r t.regs) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have small : n ≤ 32 := by omega
  have dest : sp - word n + 64 = sp + 32 + word (32 - n) := by
    rw [← shortDest _ small, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.add_assoc 32 (-word n), BitVec.add_comm 32 (-word n),
      BitVec.add_assoc (-word n)]
    rfl
  cases first <;>
    simp only [copySite, scanStart, scanCount, slotBase, narrowAt,
      Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [start, count, src, dst, BitVec.reduceAdd, zeroAdd]
    rw [ite_eq_right (by simp [word]; omega)]
    x86_block code
    simp only [BitVec.reduceAdd, BitVec.add_comm (word off) data,
      shortDest _ small, dest, shortLow small, count]
    have branch : ((!(BitVec.zeroExtend 64 (BitVec.truncate 32 (word n &&& 4)) == 0)) = true)
        ↔ 4 ≤ n := by interval_cases n <;> decide
    simp only [branch, BitVec.add_assoc]
  · split
    · exact ⟨(ex.2 1049 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨(ex.2 830 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split
  · exact ⟨(ex.2 1030 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, And.intro rfl rfl⟩
  exact ⟨(ex.2 732 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, And.intro rfl rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
