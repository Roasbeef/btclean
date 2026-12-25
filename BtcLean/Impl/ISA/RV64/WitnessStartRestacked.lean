import BtcLean.Impl.ISA.RV64.WitnessStartAsked
import BtcLean.Impl.ISA.RV64.WitnessStartListed

/-!
  # verifyWitnessProgram has the witness on the main stack on RV64
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word readLE)
open BtcLean.Impl.ISA.Loop (Rows)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- setStack has put the items `rest` on the main stack. The list of scripts has the
new entry. -/
structure Restacked (A : Ask) (J : Word → Prop) (cost : Nat) (script : List UInt8)
    (arr : Word) (capacity : Nat) (text : Word) (size : Nat) (rest : List Item) (off : Nat)
    (t : State) : Prop where
  /-- The place and the memory. -/
  site : Site A.G J A.f A.d A.rs [] cost A.words off t
  /-- A new input was free at the entry, or it lies in a range that the function
  writes itself. -/
  fresh : ∀ x, J x → ¬A.G.H.live A.G.start x ∨ ∃ r ∈ A.own, Hits r x
  /-- The list. -/
  listed : Listed A.G J A.table A.count script arr capacity text size t.mem
  /-- The number of items. -/
  count : readLE t.mem (A.G.vm + 296) 8 = word rest.length
  /-- The rows. -/
  rows : Rows t.mem A.G.main rest

end BtcLean.Impl.ISA.RV64.WitnessStart
