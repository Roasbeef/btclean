import BtcLean.Impl.ISA.X86.HashServices
import BtcLean.Impl.ISA.X86.LoopModelPrices

/-!
  # The library of the example runs the linked hash functions on x86-64

  The model of the Go runtime answers the calls of btcd's allocator and of the functions that
  parse and check keys and signatures. For the hash functions the library takes every reply that
  their linked code can give.

  Checked claims:
  * Every byte that the program cannot write is in use, so no call of the runtime changes it.
  * The library meets all contracts of the script loop.
-/

namespace BtcLean.Impl.ISA.X86.Model

/-- The library of the example. -/
noncomputable def linkedLibrary : Library := Services.splitLibrary permissions arena

/-- The stack of the largest call that hashes a tag and a message. -/
def reach : Nat := 1568

/-- The bytes that the program cannot write lie below the arena or above the stack. -/
theorem walled : Walled permissions heap := by
  intro m x no _
  have out : x.toNat < 0x4000000 ∨ 2 ^ 47 ≤ x.toNat := by
    by_contra! inside
    exact no inside
  constructor
  · change x.toNat < 0x4000000 + 8 * arena.used m ∨ 0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat
    omega
  change x.toNat < 0x7a0000000000 ∨ _
  omega

/-- One library meets all contracts of the loop. -/
theorem services {d : Nat} (deep : 1192 ≤ d) :
    Loop.Runtime permissions linkedLibrary heap ⟨d, 32, 0, 32, 0, 0, 32⟩ :=
  Services.split_services usable user walled deep

/-- The library verifies ECDSA signatures with any depth of stack. -/
theorem verifies {d fee : Nat} (I : BtcLean.Impl.Btcd.RiscV.Word → Prop)
    (start : BtcLean.Impl.Btcd.RiscV.Memory) :
    Ecdsa.Verifies permissions linkedLibrary heap d fee I start :=
  Services.split_verifies user walled I start

end BtcLean.Impl.ISA.X86.Model
