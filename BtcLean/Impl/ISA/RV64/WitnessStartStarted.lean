import BtcLean.Impl.ISA.RV64.WitnessStartAsk
import BtcLean.Impl.ISA.RV64.WitnessStartListed

/-!
  # verifyWitnessProgram has returned nil on RV64
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.Loop (Stacked)
open BtcLean.Impl.ISA.Multisig (Item)

/-- The function has returned nil. The list of scripts has the entry `script`, and
the main stack holds `rest`. -/
structure Started (A : Ask) (J : Word → Prop) (cost : Nat) (script : List UInt8)
    (arr : Word) (capacity : Nat) (text : Word) (size : Nat) (rest : List Item) (t : State) :
    Prop where
  /-- The caller continues. -/
  leaves : Leaving A.G A.f A.rs cost A.link t
  /-- The answer is nil. -/
  nil : t.regs 10 = 0
  /-- The first inputs have their values. -/
  same : ∀ x, A.G.I x → t.mem x = A.G.start x
  /-- A new input was free at the entry, or it lies in a range that the function
  writes itself. -/
  fresh : ∀ x, J x → ¬A.G.H.live A.G.start x ∨ ∃ r ∈ A.own, Hits r x
  /-- It is in use now. -/
  live : ∀ x, J x → A.G.H.live t.mem x
  /-- The list. -/
  listed : Listed A.G J A.table A.count script arr capacity text size t.mem
  /-- The main stack. -/
  stack : Stacked A.G.p A.G.I t.mem (A.G.vm + 296) A.G.main A.G.rows rest

end BtcLean.Impl.ISA.RV64.WitnessStart
