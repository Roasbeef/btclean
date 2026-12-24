import BtcLean.Impl.ISA.RV64.TaprootChoice

/-!
  # The options that a caller of the BIP341 signature hash passes on RV64

  The last argument of the function is a slice of pointers to closures.

  Checked claims:
  * The statement gives each closure its place in the slice and its contract.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The options of the caller, as closures with their meaning. -/
abbrev Choices := List (Word × (Picked → Picked))

/-- The selection after all options. -/
def picked (cs : Choices) : Picked := cs.foldl (fun x c => c.2 x) (none, none)

/-- The table of closures at `list`, and the contract of each closure. -/
structure Offers (p : Permissions) (lib : Library) (H : GoHeap) (e price : Nat) (I : Word → Prop)
    (start : Memory) (list : Word) (cs : Choices) : Prop where
  /-- The table is aligned. -/
  aligned : list.toNat % 8 = 0
  /-- The table is an input. -/
  table : Span (fun x => p.readable x ∧ I x) list (8 * cs.length)
  /-- Its entries. -/
  entry : ∀ j (h : j < cs.length), readLE start (list + word (8 * j)) 8 = cs[j].1
  /-- Each closure serves its call. -/
  serves : ∀ c ∈ cs, Choice p lib H e price I start c.1 c.2

end BtcLean.Impl.ISA.RV64.Taproot
