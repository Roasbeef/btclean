import BtcLean.Impl.ISA.LoopWitnessHeld

/-!
  # The witness of an input in btcd's memory

  This is a witness whose items fit the main stack of the engine. This module does not
  depend on the architecture.

  Checked claims:
  * These facts depend only on the inputs of the loop.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The engine at `vm` refers to the witness of the input `i` and to the bytes of
the program. The items are in the order of the stack, so the last one of the witness is
the first one here. -/
structure WitnessInput (p : Permissions) (vm : Word) (i : Nat) (prog : Word)
    (program : List UInt8) (wit : Word) (items : List Item) (room : Nat) (I : Word → Prop)
    (m : Memory) : Prop extends WitnessHeld p vm i prog program wit items room I m where
  /-- They fit the main stack, if the last one is a script. -/
  few : items.length ≤ 1001

variable {p : Permissions} {vm prog wit : Word} {i room : Nat} {program : List UInt8}
  {items : List Item} {I J : Word → Prop} {m heap : Memory}

/-- These facts depend only on the inputs. -/
theorem WitnessInput.steady (h : WitnessInput p vm i prog program wit items room I m)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    WitnessInput p vm i prog program wit items room J heap :=
  ⟨h.toWitnessHeld.steady same, h.few⟩

end BtcLean.Impl.ISA.Loop
