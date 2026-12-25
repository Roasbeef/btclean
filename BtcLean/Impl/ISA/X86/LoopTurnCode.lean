import BtcLean.Impl.ISA.X86.LoopClear
import BtcLean.Impl.ISA.X86.LoopStep
import BtcLean.Impl.ISA.X86.LoopStepCode

/-!
  # The code at the end of a script on x86-64

  Checked claims:
  * The structure `TurnCode` lists the code and the runtime calls that the end of
    every script needs. It does not depend on the list of scripts.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code and the runtime calls for the end of a script. The runtime calls get
`d` bytes of the stack. -/
structure TurnCode (j : Job) (lib : Library) (d : Nat) : Prop where
  /-- The code of Step. -/
  code : ∀ I m, j.extra I m → StepCode j.p I m
  /-- The code of the loop. -/
  loop : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop)
  /-- The removal of the altstack. -/
  clear : ∀ I m, j.extra I m → ClearCode j.p lib j.H d I m
  /-- The code and the runtime calls for a script error. -/
  error : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m
  /-- The stack for DropN. -/
  deep : 208 + d ≤ j.need ∧ 272 ≤ j.need

end BtcLean.Impl.ISA.X86.Loop
