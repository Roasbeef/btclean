import BtcLean.Impl.ISA.RV64.LoopCalls
import BtcLean.Impl.ISA.RV64.LoopError
import BtcLean.Impl.ISA.RV64.LoopPush
import BtcLean.Impl.ISA.RV64.PushNumber

/-!
  # What the RV64 loop needs from the opcode proofs

  The dispatcher calls a function for 56 opcode bytes. It handles the others
  itself. This structure lists what the function proofs have to show and
  what the blocks of the dispatcher need from the linked image, the library and
  the heap budget.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages

/-- The obligations for one script. The function proofs plug in here. -/
structure Obligations (j : Job) (lib : Library) : Prop where
  /-- The dispatcher and the opcode table. -/
  known : ∀ I m, j.extra I m → Dispatches j.p I m
  /-- The write barrier is off. -/
  barrier : ∀ I m, j.extra I m → BarrierOff j.p I m
  /-- The code and the runtime calls for the push of a number. -/
  push : ∀ v m, j.extra v.I m → PushCode (ground j v m) lib
  /-- The code and the runtime calls for a script error. -/
  error : ∀ v m, j.extra v.I m → ErrorCode (ground j v m) lib
  /-- The stack for the push of a number. -/
  deep : 120 ≤ j.need
  /-- The heap for the push of a number. -/
  number : j.H.charge 9 ≤ j.fee
  /-- The heap for a script error with a message. -/
  message : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee
  /-- The opcodes with a function of their own. -/
  calls : ∀ (op : UInt8) (off : Nat) (fn : Word),
    (op.toNat, off, fn) ∈ opcodeSites → Runs j lib fn opcodeArgs op
  /-- The opcodes that call a method of the main stack with a number. -/
  methods : ∀ (op : UInt8) (n off : Nat) (fn : Word),
    (op.toNat, n, off, fn) ∈ stackSites → Runs j lib fn (stackArgs n) op
  /-- OP_VERIFY. -/
  verify : Runs j lib btcdRV64AbstractVerifyBase (verifyArgs 20) 105
  /-- OP_NIP. -/
  nip : Leaves j lib btcdRV64NipNBase (stackArgs 1) 119 (· 13)
  /-- OP_TUCK. -/
  tuck : Runs j lib btcdRV64TuckBase tuckArgs 125

end BtcLean.Impl.ISA.RV64.Loop
