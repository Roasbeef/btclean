import BtcLean.Impl.ISA.RV64.Chain.Shape

/-!
  # The type `Movable`

  This type belongs to `TreeLibrary.lean`:
  the tree functions of the C++ library on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry heapScratch)
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {t : Shape}
  {xs ys : List Word} {h x y : Word}

/-- The first 32 bytes of a node. -/
abbrev links (a : Word) : Word × Nat := (a, 32)

/-- The function may change the links of the nodes `xs`. They are apart from each
other and from the stack `s` of the function. -/
structure Movable (p : Permissions) (s : Word × Nat) (xs : List Word) : Prop where
  /-- The program may use the bytes. -/
  own : ∀ x ∈ xs, Owned p.readable p.writable 8 (links x)
  /-- They are not on the stack. -/
  gap : ∀ x ∈ xs, Apart s (links x)
  /-- The nodes are apart. -/
  apart : xs.Pairwise fun x y => Apart (links x) (links y)

end BtcLean.Impl.ISA.RV64.Chain
