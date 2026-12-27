import BtcLean.Impl.ISA.X86.EngineRefusesEmpty
import BtcLean.Impl.ISA.X86.EngineRefusesSpends

/-!
  # The services for every kind of spend on x86-64

  NewEngine asks the runtime for more things if there is a witness program or a redeem script.

  Checked claims: this module contains only a definition.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Execute (Blocks)

/-- What the linked program and the runtime provide for every kind of spend, besides the
supplies of Execute. -/
structure SpendServices (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs : Word) (pk : List UInt8) : Prop where
  /-- The calls for a redeem script need a deeper stack. -/
  deep : RedeemStack p live respond m r f old fs
  /-- The runtime can copy the error for two empty scripts. -/
  nothing : Runtime p respond live ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩
  /-- The functions that look for a witness program. -/
  helpers : WitnessImage p live m old
  /-- The runtime can copy an error of the witness rule. -/
  box : RefusalRuntime p live respond old fs r f m
  /-- The function that builds a push, and memequal. -/
  code : PushCode p live m old
  /-- The runtime answers the requests of this function. -/
  answers : ∀ src n, n ≤ 75 → PushRuntime p live respond old fs r f m src n
  /-- The address of a locking script that is not empty is not nil. -/
  present : pk ≠ [] → r 0 ≠ 0
  /-- Memory is readable in blocks of 256 bytes. -/
  blocks : Blocks p

end BtcLean.Impl.ISA.X86.NewEngine
