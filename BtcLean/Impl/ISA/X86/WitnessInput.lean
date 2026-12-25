import BtcLean.Impl.ISA.X86.ScriptHashResult
import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # The record `WitnessInput`

  The witness of an input: the vector at `vec` holds the items `rows`.

  Checked claims: none. The module only states the type for `WitnessProgramStart`.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendError)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The witness of an input: the vector at `vec` holds the items `rows`. -/
structure WitnessInput (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (vec src : Word) (rows : List StackRow) : Prop where
  /-- The first two fields can be read. -/
  read : UserSpan p.readable vec 16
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

end BtcLean.Impl.ISA.X86.Witness
