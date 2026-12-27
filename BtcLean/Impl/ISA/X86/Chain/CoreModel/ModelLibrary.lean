import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Arena
import BtcLean.Impl.ISA.X86.Chain.CoreModel.Images
import BtcLean.Impl.ISA.X86.Chain.CoreModel.Library
import BtcLean.Impl.ISA.X86.SlotLibrary

/-!
  # The library and the allocator of the model on x86-64

  The allocator is that of the model for RV64.

  Checked claims:
  * `core_allocator`: the allocator meets its contract on x86-64.
  * `model_covers`: the library of the model meets each contract.
  * `model_host`: the library respects the rights of the program.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (arena arena_allocator arena_data coreHeap)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {blank : Memory}

/-- The allocator meets its contract. -/
theorem core_allocator : Allocator rights (coreHeap blank) where
  live _ ready := slotLibrary_replies (p := rights) (w := 2 ^ 46) (arena := arena) (blank := blank)
    (fun i lt => have own := arena_data i lt; ⟨own.1.1, own.1.2, own.2.2⟩) (by decide) (by decide)
    (by decide) ready
  blocks := arena_allocator.blocks

/-- The library of the model. Its clock shows zero. -/
abbrev modelLibrary (blank : Memory) : Library := coreLibrary (p := rights) (coreHeap blank) (· = 0)

/-- It meets each contract. -/
theorem model_covers (k : Part) :
    (modelLibrary blank).Covers (k.library (p := rights) (coreHeap blank) (· = 0)) :=
  coreLibrary_covers (shows := (· = 0)) (now := 0) core_allocator rfl (by decide) k

/-- The library respects the rights of the program. -/
theorem model_host : Host rights (modelLibrary blank) thread :=
  host (fun _ _ => coreLibrary_frozen core_allocator) (model_covers .bytes)

end BtcLean.Impl.ISA.X86.Chain.CoreModel
