import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.RV64.WitnessStartAsk

/-!
  # The main stack after setStack on RV64

  This is what verifyWitnessProgram needs to check the length of each item. It does not depend on
  the list of scripts.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word readLE)
open BtcLean.Impl.ISA.Loop (Rows)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The items `rest` are on the main stack, and execution is at the offset `off`. -/
structure Stocked (A : Ask) (J : Word → Prop) (cost : Nat) (rest : List Item) (off : Nat)
    (t : State) : Prop where
  /-- The place and the memory. -/
  site : Site A.G J A.f A.d A.rs [] cost A.words off t
  /-- The number of items. -/
  count : readLE t.mem (A.G.vm + 296) 8 = word rest.length
  /-- The rows. -/
  rows : Rows t.mem A.G.main rest

end BtcLean.Impl.ISA.RV64.WitnessStart
