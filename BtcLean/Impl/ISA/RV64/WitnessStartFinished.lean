import BtcLean.Impl.ISA.RV64.WitnessStartAsk

/-!
  # verifyWitnessProgram returns nil on RV64

  The items on the main stack are short. This does not depend on the list of scripts.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Memory State Word)
open BtcLean.Impl.ISA.Loop (Stacked)
open BtcLean.Impl.ISA.Multisig (Item)

/-- The function has returned nil, and the main stack holds `rest`. The memory was `m` after
setStack. -/
structure Finished (A : Ask) (J : Word → Prop) (cost : Nat) (rest : List Item) (m : Memory)
    (t : State) : Prop where
  /-- The caller continues. -/
  leaves : Leaving A.G A.f A.rs cost A.link t
  /-- The answer is nil. -/
  nil : t.regs 10 = 0
  /-- The inputs have their values. -/
  same : ∀ x, A.G.I x ∨ J x → t.mem x = m x
  /-- The new ones are in use. -/
  live : ∀ x, J x → A.G.H.live t.mem x
  /-- The main stack. -/
  stack : Stacked A.G.p A.G.I t.mem (A.G.vm + 296) A.G.main A.G.rows rest

end BtcLean.Impl.ISA.RV64.WitnessStart
