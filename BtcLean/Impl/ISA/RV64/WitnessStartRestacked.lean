import BtcLean.Impl.ISA.RV64.WitnessStartAsked
import BtcLean.Impl.ISA.RV64.WitnessStartListed
import BtcLean.Impl.ISA.RV64.WitnessStartStocked

/-!
  # verifyWitnessProgram has the witness on the main stack on RV64
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.Multisig (Item)

/-- setStack has put the items `rest` on the main stack. The list of scripts has the
new entry. -/
structure Restacked (A : Ask) (J : Word → Prop) (cost : Nat) (script : List UInt8)
    (arr : Word) (capacity : Nat) (text : Word) (size : Nat) (rest : List Item) (off : Nat)
    (t : State) : Prop extends Stocked A J cost rest off t where
  /-- A new input was free at the entry, or it lies in a range that the function
  writes itself. -/
  fresh : ∀ x, J x → ¬A.G.H.live A.G.start x ∨ ∃ r ∈ A.own, Hits r x
  /-- The list. -/
  listed : Listed A.G J A.table A.count script arr capacity text size t.mem

end BtcLean.Impl.ISA.RV64.WitnessStart
