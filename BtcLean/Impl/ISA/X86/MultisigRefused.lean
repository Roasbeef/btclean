import BtcLean.Impl.ISA.X86.MultisigFailed

/-!
  # The state after btcd's x86-64 opcodeCheckMultiSig has refused the stack

  A call that removes an operand may change the array of the main stack too. So
  a refusal allows more changes than an error of the signature checks.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The two words of the engine that the opcode writes, and the array of the
main stack. -/
def wide (c : Call) : List (Word × Nat) := gaps c.vm ++ [(c.main, 24 * c.rows)]

/-- The state after the opcode has returned an error for its operands. -/
structure Refused (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start : Memory) (cost : Nat) (t : State) : Prop where
  /-- Execution is at the return address with the caller's stack. -/
  run : Runs c.back (sp + word 600) c.thread t
  /-- The returned error is not nil. -/
  some : t.regs 0 ≠ 0
  /-- The changes since the entry. -/
  stage : Stage p H layout (wide c) sp c.thread depth I start start [] cost t.mem

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp : Word} {depth cost more : Nat}
  {c : Call} {start : Memory} {t : State}

/-- A higher bound on the heap use. -/
theorem Refused.weaken (h : Refused p H I sp depth c start cost t) (le : cost ≤ more) :
    Refused p H I sp depth c start more t :=
  { h with stage := h.stage.weaken le }

end BtcLean.Impl.ISA.X86.Multisig
