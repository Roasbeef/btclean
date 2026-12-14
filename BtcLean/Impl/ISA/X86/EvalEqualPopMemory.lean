import BtcLean.Impl.ISA.X86.EvalEqualPopSave

/-!
  # Framing the popstack writes

  The helper saves two registers and the guard in the reserved
  frame and writes just the end field in the main vector.

  Checked claims:
  * `afterPopRead` gives the frame outside those two ranges.
  * `afterPopSaved` recovers the three observed words.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

variable {low guard bp a : Word} {n : Nat}

/-- Memory after the popstack spills and occupied-end update. -/
def afterPop (m : Memory) (low bp stack guard array : Word) : Memory :=
  storeLE 8 (popSaves m low bp stack guard) (stack + 8) (array + 48)

/-- The helper's frame stores preserve any disjoint read. -/
theorem popSavesRead (outside : DisjointRead low 40 a n) :
    readLE (popSaves m low bp stack guard) a n = readLE m a n := by
  erw [popSaves, (outside.storeField 8 8 (by decide)).read_store,
    (outside.storeField 24 8 (by decide)).read_store,
    (outside.storeField 32 8 (by decide)).read_store]

/-- The new stack end and the three spills preserve all other reads. -/
theorem afterPopRead (outside : DisjointRead low 40 a n)
    (other : DisjointRead (stack + 8) 8 a n) :
    readLE (afterPop m low bp stack guard array) a n = readLE m a n := by
  rw [afterPop, other.read_store, popSavesRead outside]

/-- The saved guard, main object and frame pointer survive the only
write to the vector header. -/
theorem afterPopSaved (apart : DisjointRead stack 24 low 40)
    (m : Memory) (bp guard array : Word) :
    let heap := afterPop m low bp stack guard array
    readLE heap (low + 8) 8 = guard ∧ readLE heap (low + 24) 8 = stack ∧
      readLE heap (low + 32#64) 8 = bp := by
  have gap := apart.storeField 8 8 (by decide)
  dsimp only [afterPop, popSaves]
  constructor
  · erw [(gap.field 8 8 (by decide)).read_store, Scan.read_eight]
  constructor
  · erw [(gap.field 24 8 (by decide)).read_store,
      DisjointRead.read_field _ _ 8 24 _ 8 8 (by decide), Scan.read_eight]
  erw [(gap.field 32 8 (by decide)).read_store,
    DisjointRead.read_field _ _ 8 32 _ 8 8 (by decide),
    DisjointRead.read_field _ _ 24 32 _ 8 8 (by decide), Scan.read_eight]

end BtcLean.Impl.ISA.X86.Eval.Equal
