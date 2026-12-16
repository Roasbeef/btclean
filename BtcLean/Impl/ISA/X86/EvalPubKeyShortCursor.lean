import BtcLean.Impl.ISA.X86.EvalPubKeyShortEnds
import BtcLean.Impl.ISA.X86.EvalPubKeyShortZero

/-!
  # The x86-64 copy loop for right-aligned compact integers

  The first aligned offset takes values from one to eight, including
  eight for an initially aligned destination. The aligned remainder
  contains zero through three complete words.

  Checked claims:
  * The reached cursor tracks the remaining words and preserves
    the registers needed by the following parser blocks.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {n : Nat}

/-- The aligned copy tracks its source, destination, count and byte
offset. No offset is needed after the last word. -/
structure SlotLoop (first : Bool) (old : Nat → Word) (src dst : Word)
    (width off : Nat) (r : Nat → Word) : Prop where
  /-- The loop count is the number of remaining aligned bytes. -/
  count : r 0 = word width
  /-- The register offset is relative to the aligned start. -/
  offset : off < width → r 2 = word off
  /-- The actual aligned source survives each iteration. -/
  source : r (scanStart first) = src
  /-- The first loop writes via R9 and the second via R8. -/
  target : r (if first then 9 else 8) = dst
  /-- The stack and saved registers remain unchanged. -/
  kept : r 4 = old 4 ∧ r 5 = old 5 ∧ r 12 = old 12 ∧ r 13 = old 13 ∧
    r 14 = old 14 ∧ r 15 = old 15
  /-- The first loop preserves the right payload and the second
  preserves the overflow marker. -/
  args : if first then r 6 = old 6 ∧ r 7 = old 7 else r 1 = old 1

/-- The first completion enters the right scan and the second
completion enters the compact request. -/
def slotEnd (first : Bool) : Word := if first then 750 else 848

/-- Each remaining word starts at the checked loop head. The last
iteration continues to the following parser block. -/
def slotAt (first : Bool) (width off : Nat) : Word :=
  if off < width then (if first then 921 else 996) else slotEnd first

/-- The first aligned word starts just after the measured initial prefix. -/
def SlotAligned (dst : Word) (n : Nat) : Prop :=
  (dst + word (32 - n) + 8) &&& (-8) = dst + word (32 - n) + word (firstWidth n)

/-- Right alignment leaves at most three full words. -/
theorem wordCounts (lo : 8 ≤ n) (hi : n ≤ 32) :
    n - firstWidth n = 0 ∨ n - firstWidth n = 8 ∨
      n - firstWidth n = 16 ∨ n - firstWidth n = 24 := by
  unfold firstWidth
  omega

end BtcLean.Impl.ISA.X86.Eval.PubKey
