import BtcLean.Impl.ISA.Direct
import RattleSegmentRun
import RattleSignatureHeader

/-!
  # Signed size bounds and header validation in btcd

  The size is a nonnegative Go int excluding the hash type. No
  permission for the input bytes is needed on either size error.
  Only a matching tag requires permission for the length byte.

  Checked claims:
  * A signed check accepts exactly sizes 8 through 72.
  * The selected branch and exact cycle count agree in both tested
    Rattle dialects, including each of four early error paths.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The size checks distinguish short, long and admissible nonnegative
slice lengths with no read of the signature. -/
theorem signature_bounds {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (size : r 1 = word n) (small : n < 2 ^ 63) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 47, r, f, m, fs⟩ (fun k t =>
      k = (if n < 8 then 2 else 5) ∧
      t.pc = btcdAMD64CheckSignatureEncodingBase +
        (if n < 8 then 1249 else if 72 < n then 1185 else 74) ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  rattle_block mapped
  have lower : (r 1).toInt < (8 : Word).toInt ↔ n < 8 := by
    rw [size, word_signed small, show (8 : Word).toInt = 8 from rfl]
    omega
  by_cases short : n < 8
  · rw [ite_eq_left (decide_eq_true (lower.mpr short))]
    simp only [ite_eq_left short]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by rw [decide_eq_true_eq, lower]; exact short)]
  simp only [ite_eq_right short]
  rattle_block mapped
  have upper : (72 : Word).toInt < (r 1).toInt ↔ 72 < n := by
    rw [size, word_signed small, show (72 : Word).toInt = 72 from rfl]
    omega
  by_cases long : 72 < n
  · rw [ite_eq_left (decide_eq_true (upper.mpr long)), ite_eq_left long]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by rw [decide_eq_true_eq, upper]; exact long), ite_eq_right long]
  exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first four error targets, the size and tag guards on the two
reads, and the exact cycle count up to the first inner length check. -/
def HeaderResult (n : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) : Prop :=
  let b := (m (r 3 + 1)).zeroExtend 64
  let readLength := 8 ≤ n ∧ n ≤ 72 ∧ m (r 3) = 0x30
  k = (if n < 8 then 2 else if 72 < n then 5 else if m (r 3) = 0x30 then 12 else 7) ∧
  t.pc = btcdAMD64CheckSignatureEncodingBase +
    (if n < 8 then 1249 else if 72 < n then 1185 else
      if m (r 3) ≠ 0x30 then 1121 else if b ≠ r 1 - 2 then 1058 else 105) ∧
  t.regs = (if readLength then put (put r 6 b) 8 (r 1 - 2) else r) ∧
  t.fsBase = fs ∧ t.mem = m

/-- The linked length, tag and encoded-length tests run until the
first failure or the inner length check. No branch may require access
to a byte past the first failed guard. -/
theorem signature_checked_header {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (tag : 8 ≤ n → n ≤ 72 → UserSpan p.readable (r 3) 1)
    (length : 8 ≤ n → n ≤ 72 → m (r 3) = 0x30 → UserSpan p.readable (r 3 + 1) 1) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 47, r, f, m, fs⟩ (HeaderResult n r m fs) := by
  apply (signature_bounds mapped ex size small).thenRun
  rintro k ⟨pc, regs, flags, mem, base⟩ ⟨count, atPC, regsEq, fsEq, memEq⟩
  dsimp only at atPC regsEq fsEq memEq
  subst k pc regs base mem
  by_cases short : n < 8
  · have no : ¬8 ≤ n := by omega
    simp only [HeaderResult, ite_eq_left short, no, false_and, ↓reduceIte]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  by_cases long : 72 < n
  · have no : ¬n ≤ 72 := by omega
    simp only [HeaderResult, ite_eq_right short, ite_eq_left long, no, false_and, and_false, ↓reduceIte]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  have lo : 8 ≤ n := by omega
  have hi : n ≤ 72 := by omega
  simp only [HeaderResult, ite_eq_right short, ite_eq_right long, lo, hi, true_and]
  refine (signature_header mapped ex (tag lo hi) (length lo hi)).mono ?_
  rintro j u ⟨rfl, out⟩
  refine ⟨?_, out⟩
  split <;> rfl

#assert_axioms signature_bounds
#assert_axioms signature_checked_header

end BtcLean.Impl.ISA.X86.Rattle
