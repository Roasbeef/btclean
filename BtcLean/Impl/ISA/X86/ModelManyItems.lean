import BtcLean.Impl.ISA.X86.EngineLongSupplies
import BtcLean.Impl.ISA.X86.EngineProgramGiven
import BtcLean.Impl.ISA.X86.LoopModelPrices
import BtcLean.Impl.ISA.X86.LoopRowsLibrary
import BtcLean.Impl.ISA.X86.ModelLibrary
import BtcLean.Impl.ISA.X86.ModelRuntime

/-!
  # The example runtime serves scripts that start with more than 1,000 items on x86-64

  Such a script needs a longer table for the main stack. The allocator of the example has enough
  heap for it.

  Checked claims:
  * The runtime moves the table for a P2WSH script with every witness that fits in a block.
  * It also does so for a tapscript.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.ISA.X86.NewEngine

variable {count d : Nat}

/-- What the example keeps for the copy of the stack and for longer tables. -/
def spares : Nat := 2 ^ 32

/-- The copy of a stack within the limit is cheap. -/
theorem copy_cheap : ∀ n ≤ 1000, heap.charge (24 * n) ≤ spares := fun n few => by
  change 8 * ((24 * n + 7) / 8) ≤ 2 ^ 32
  omega

/-- The runtime of the example serves a long witness of a P2WSH script. -/
theorem long_witness (few : count ≤ 4000000) :
    LongWitness permissions linkedLibrary heap d count spares where
  grows := (Services.rows_services usable d).guarded.joined walled user
  price := by
    refine ⟨128, Services.row_price arena, ?_⟩
    change 3 * (count - 1) * 128 + 8 * ((24 * (count - 1) + 7) / 8) +
      (4 * (count - 1) + 2007) * 128 ≤ 2 ^ 32
    omega

/-- It also serves a tapscript that starts with many items. -/
theorem long_supplies (few : count ≤ 4000001) :
    LongSupplies permissions linkedLibrary heap d count spares where
  grows := (Services.rows_services usable d).guarded.joined walled user
  price := by
    refine ⟨128, Services.row_price arena, ?_⟩
    change 3 * (count - 1) * 128 + 8 * ((24 * (count - 1) + 7) / 8) ≤ 2 ^ 32
    omega

end BtcLean.Impl.ISA.X86.Model
