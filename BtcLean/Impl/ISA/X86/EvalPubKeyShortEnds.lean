import BtcLean.Impl.ISA.X86.EvalPubKeyShortPartial

/-!
  # The two outer words of a right-aligned compact integer

  A significant payload of at least eight bytes has a complete first
  and last word. These stores agree on any overlap. The aligned
  loop starts within the first eight bytes.

  Checked claims:
  * Both outer stores preserve the padding and supply the prefix
    needed by the later loop.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {m : Memory} {src dst : Word} {a : List UInt8} {n : Nat}

/-- The first aligned word starts this many bytes into the payload.
An initially aligned payload advances by a whole word. -/
def firstWidth (n : Nat) : Nat := (n - 1) % 8 + 1

/-- A right-aligned copy writes its first and last words before
entering the aligned loop. -/
def outerWords (m : Memory) (src dst : Word) (n : Nat) : Memory :=
  let low := storeLE 8 m (dst + word (32 - n)) (readLE m src 8)
  storeLE 8 low (dst + 24) (readLE low (src + word (n - 8)) 8)

/-- Both outer words use the original payload. The prefix available
to the copy loop runs through the first aligned boundary. -/
theorem outerWords_prefix (source : FieldAt m src a)
    (zero : FieldAt m dst (List.replicate 32 0)) (gap : DisjointRead dst 32 src a.length)
    (lo : 8 ≤ a.length) (hi : a.length ≤ 32) :
    PartialField m (outerWords m src dst a.length) dst a (firstWidth a.length) := by
  have first := (PartialField.initial zero hi).store (off := 0) (width := 8)
    (n := 8) source gap (by decide) (by omega) (by omega)
  have last := first.store (off := a.length - 8) (width := 8)
    (n := firstWidth a.length) source gap (by decide) (by omega) (by unfold firstWidth; omega)
  rw [show 32 - a.length + (a.length - 8) = 24 by omega, Nat.add_zero,
    show word 0 = 0#64 from rfl, BitVec.add_zero] at last
  exact last

/-- These field lengths and loop offsets survive a 32-bit register move. -/
theorem shortLow (small : n ≤ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (word n)) = word n := by
  apply BitVec.eq_of_toNat_eq
  simp [word]
  omega

/-- Subtracting the field length from the end of the compact slot
gives the right-aligned destination. -/
theorem shortDest (dst : Word) (hi : n ≤ 32) :
    dst - word n + 32 = dst + word (32 - n) := by
  rw [show dst - word n + 32 = dst + ((32 : Word) - word n) by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-word n)]]
  exact congrArg (dst + ·) (Tokenizer.word_sub hi)

/-- Adding the signed displacement minus eight to the measured
count gives the offset of the final full word. -/
theorem shortTail (lo : 8 ≤ n) : word n + -8 = word (n - 8) := by
  rw [← BitVec.sub_eq_add_neg]
  exact Tokenizer.word_sub lo

end BtcLean.Impl.ISA.X86.Eval.PubKey
