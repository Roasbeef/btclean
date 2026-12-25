import BtcLean.Impl.ISA.X86.LoopErrorCode
import BtcLean.Impl.ISA.X86.LoopNipTuck
import BtcLean.Impl.ISA.X86.LoopVerifyCall
import BtcLean.Impl.ISA.X86.NumberPush

/-!
  # What the x86-64 loop needs from the opcode proofs

  The dispatcher calls a function for 56 opcode bytes. It handles the others
  itself. This structure lists what the function proofs have to show and
  what the blocks of the dispatcher need from the linked image, the library and
  the heap budget.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages

/-- The obligations for one script. The function proofs plug in here. The calls
of the runtime get `d` bytes of the stack. -/
structure Obligations (j : Job) (lib : Library) (d : Nat) : Prop where
  /-- The dispatcher and the opcode table. -/
  known : ∀ I m, j.extra I m → Dispatches j.p I m
  /-- The code and the runtime calls for the push of a number. The write barrier
  is off. -/
  push : ∀ I m, j.extra I m → PushCode j.p lib j.H d I m
  /-- The code and the runtime calls for a script error. -/
  error : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m
  /-- The stack for the push of a number. -/
  deep : 120 + d ≤ j.need
  /-- The heap for the push of a number. -/
  number : j.H.charge 9 ≤ j.fee
  /-- The heap for a script error with a message. -/
  message : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee
  /-- The opcodes with a function of their own. -/
  calls : ∀ (op : UInt8) (off n : Nat) (fn : Word),
    (op.toNat, off, n, fn) ∈ opcodeSites → Handles j lib fn opcodeArgs op
  /-- The opcodes that call a method of the main stack with a number. -/
  methods : ∀ (op : UInt8) (n off : Nat) (fn : Word),
    (op.toNat, n, off, fn) ∈ stackSites → Handles j lib fn (stackArgs n) op
  /-- OP_VERIFY. -/
  verify : Handles j lib btcdAMD64AbstractVerifyBase (verifyArgs 20) 105
  /-- OP_NIP. -/
  nip : Leaves j lib btcdAMD64NipNBase (stackArgs 1) 119 (· 7)
  /-- OP_TUCK. -/
  tuck : Handles j lib btcdAMD64TuckBase tuckArgs 125

end BtcLean.Impl.ISA.X86.Loop
