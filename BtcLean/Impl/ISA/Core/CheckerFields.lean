import BtcLean.Impl.ISA.Initial
import BtcLean.Impl.ISA.RuntimeData

/-!
  # Core transaction checker arguments on both Linux targets

  The two linked ECDSA methods use the same checker layout. The
  vtable pointer belongs to each target's loader. The selected
  input, transaction, amount and absent cache are caller data.

  Checked claims:
  * Reads covering the checker carry all four fields to a later state.
  * A disjoint stack frame preserves the checker.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The checker names the transaction, selected input and spent amount,
with no precomputed transaction cache. -/
structure CheckerFields (m : Memory) (checker tx : Word) (i : Nat) (amount : Word) : Prop where
  /-- The transaction follows the virtual table pointer. -/
  txPtr : readLE m (checker + 8) 8 = tx
  /-- The selected input occupies the four bytes before the amount. -/
  index : readLE m (checker + 20) 4 = word i
  /-- The amount is the complete 64-bit value from the spent coin. -/
  amountValue : readLE m (checker + 24) 8 = amount
  /-- A null pointer selects the path without a precomputed cache. -/
  cache : readLE m (checker + 32) 8 = 0

variable {m out : Memory} {checker tx amount sp : Word} {i size : Nat}

/-- Preserving each read inside the first 40 bytes preserves all four
checker fields for the same transaction and input. -/
theorem CheckerFields.preserved (h : CheckerFields m checker tx i amount)
    (keep : ∀ off n : Nat, off + n ≤ 40 →
      readLE out (checker + word off) n = readLE m (checker + word off) n) :
    CheckerFields out checker tx i amount :=
  ⟨(keep 8 8 (by decide)).trans h.txPtr, (keep 20 4 (by decide)).trans h.index,
    (keep 24 8 (by decide)).trans h.amountValue, (keep 32 8 (by decide)).trans h.cache⟩

/-- Writes confined to a disjoint frame preserve the checker arguments. -/
theorem CheckerFields.framed (h : CheckerFields m checker tx i amount)
    (frame : Scan.Framed m out sp size) (gap : DisjointRead sp size checker 40) :
    CheckerFields out checker tx i amount :=
  h.preserved fun off n fit => frame _ _ (gap.field off n fit)

end BtcLean.Impl.ISA.Core
