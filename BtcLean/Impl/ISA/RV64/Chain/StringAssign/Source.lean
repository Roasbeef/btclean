import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.StringStore

/-!
  # The type `Source`

  This type belongs to `StringAssign.lean`:
  assigning a string in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The string at `b` is the source of an assignment to the string at `a`. The
function uses the stack `s`. -/
structure Source (p : Permissions) (H : Heap (Data p)) (a b : Word) (s : Word × Nat) (n : Nat)
    (m : Memory) : Prop where
  /-- The new string. -/
  object : Owned p.readable p.writable 8 (a, 32)
  /-- It is in use. -/
  taken : H.Owned m a 32
  /-- It is not on the stack of the function. -/
  gap : Apart s (a, 32)
  /-- It is empty and has its place inside the object. -/
  empty : readLE m a 8 = a + 16#64
  /-- The source. -/
  source : Owned p.readable p.writable 8 (b, 32)
  /-- The source is in use. -/
  sourceTaken : H.Owned m b 32
  /-- The source is not on the stack of the function. -/
  sourceGap : Apart s (b, 32)
  /-- The two objects are apart. -/
  apart : Apart (a, 32) (b, 32)
  /-- The source is a string. -/
  string : ∃ bs, StringAt p H b n bs m ∧ ∀ q ∈ bs, Apart s q ∧ Apart (a, 32) q
  /-- It is not too long. -/
  small : n + 1 ≤ 57344
  /-- There is room for a block. -/
  room : ∃ k, H.room m (k + 1)

end BtcLean.Impl.ISA.RV64.Chain
