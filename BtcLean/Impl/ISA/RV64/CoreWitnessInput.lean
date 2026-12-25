import BtcLean.Impl.ISA.RV64.CoreRowsInput

/-!
  # The witness of a transaction input on RV64

  Checked claims:
  * The definition names the vector of the items and what a caller must know
    about it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked

/-- The witness of an input: the vector at `vec` holds the items `rows`. -/
structure WitnessInput (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (vec src : Word) (rows : List StackRow) : Prop where
  /-- The first two fields can be read. -/
  read : Span p.readable vec 16
  /-- They are aligned. -/
  even : vec.toNat % 8 = 0
  /-- They are in use. -/
  own : H.Owned base vec 16
  /-- They are not on the stack. -/
  away : Apart S (vec, 16)
  /-- The start of the items. -/
  first : readLE base vec 8 = src
  /-- The end of the items. -/
  last : readLE base (vec + 8#64) 8 = src + word (24 * rows.length)
  /-- The items. -/
  items : RowsInput H p.readable S base src rows

end BtcLean.Impl.ISA.RV64.CoreWitness
