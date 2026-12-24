import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.Spend.LegacySigning
import BtcLean.Impl.ISA.Spend.TxRead

/-!
  # The byte ranges of a Go transaction

  Go code reaches the inputs and outputs of a transaction through two tables
  of pointers. This module names every byte range on the way, at arbitrary
  addresses. Both 64-bit targets use the same layout.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

namespace TxRead

/-- The length word of a Go slice header. -/
def count (m : Memory) (base : Word) : Nat := (readLE m (base + 8) 8).toNat

/-- One entry of the pointer table that a slice header describes. -/
def entry (m : Memory) (base : Word) (j : Nat) : Word :=
  readLE m (readLE m base 8 + word (8 * j)) 8

/-- Every byte that a walk over the transaction reads has this property. -/
structure Spans (P : Word → Prop) (m : Memory) (base : Word) : Prop where
  /-- The eight header words. -/
  header : Span P base 64
  /-- The table of input pointers. -/
  ins : Span P (readLE m (base + 8) 8) (8 * count m (base + 8))
  /-- The table of output pointers. -/
  outs : Span P (readLE m (base + 32) 8) (8 * count m (base + 32))
  /-- The input records. -/
  input : ∀ j < count m (base + 8), Span P (entry m (base + 8) j) 96
  /-- The output records. -/
  output : ∀ j < count m (base + 32), Span P (entry m (base + 32) j) 32
  /-- The unlocking scripts. -/
  unlock : ∀ j < count m (base + 8),
    Span P (readLE m (entry m (base + 8) j + 40) 8) (count m (entry m (base + 8) j + 40))
  /-- The locking scripts. -/
  lock : ∀ j < count m (base + 32),
    Span P (readLE m (entry m (base + 32) j + 8) 8) (count m (entry m (base + 32) j + 8))

end TxRead

end BtcLean.Impl.ISA.Spend
