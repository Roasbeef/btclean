import BtcLean.Impl.ISA.LoopSpread
import BtcLean.Impl.ISA.StackPush

/-!
  # Room for one more script

  btcd appends the script of a witness program to its list of scripts. The array of
  the list either has a free row, or it is full and the runtime moves the list. This
  module does not depend on the architecture.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The free row after the last script, if the array of the list has one. -/
def spareRows (pl : Place) (cap : Nat) : List (Word × Nat) :=
  if pl.count < cap then [(StackPush.slot pl.table pl.count, 24)] else []

/-- btcd can append a script to the list. A full list has two scripts. -/
structure Spare (j : Job) (w : Turn) (cap : Nat) (m : Memory) : Prop where
  /-- The capacity of the list. -/
  header : readLE m (j.pl.vm + 144) 8 = word cap
  /-- The array of the list. -/
  table : j.pl.table.toNat % 8 = 0 ∧ j.pl.table.toNat + 24 * cap ≤ 2 ^ 64
  /-- The rows are inputs. -/
  records : Span (Seen j.p w.I) j.pl.table (24 * j.pl.count)
  /-- The list is full with two scripts, or it has a free row. -/
  space : (j.pl.count = 2 ∧ cap = 2) ∨ (j.pl.count < cap ∧ cap < 2 ^ 31)
  /-- btcd may write the free row. -/
  extra : Extra j w (spareRows j.pl cap) m

end BtcLean.Impl.ISA.Loop
