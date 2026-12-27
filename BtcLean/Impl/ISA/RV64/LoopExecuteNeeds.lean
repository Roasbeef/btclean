import BtcLean.Impl.ISA.RV64.LoopDispatch
import BtcLean.Impl.ISA.RV64.LoopError

/-!
  # What btcd's executeOpcode needs on RV64

  The dispatcher has its own contract. This module has the code, the opcode
  table and the runtime calls for the errors of executeOpcode.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- What executeOpcode needs besides the contract of the dispatcher. -/
structure ExecuteNeeds (j : Job) (lib : Library) : Prop where
  /-- Its code. -/
  own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode)
  /-- The opcode table. -/
  known : ∀ I m, j.extra I m → Dispatches j.p I m
  /-- The code and the runtime calls for a script error. -/
  error : ∀ v m, j.extra v.I m → ErrorCode (ground j v m) lib
  /-- The heap for a script error with a message. -/
  message : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee

end BtcLean.Impl.ISA.RV64.Loop
