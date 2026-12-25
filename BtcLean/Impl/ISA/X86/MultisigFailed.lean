import BtcLean.Impl.ISA.X86.MultisigPaused

/-!
  # The error return of btcd's opcodeCheckMultiSig on x86-64

  The opcode returns a script error when the extra item is not empty under
  NULLDUMMY and when a signature breaks a DER rule.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after the opcode has returned an error. -/
structure Failed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start first : Memory) (cost : Nat) (t : State) : Prop where
  /-- Execution is at the return address with the caller's stack. -/
  run : Runs c.back (sp + word 600) c.thread t
  /-- The returned error is not nil. -/
  some : t.regs 0 ≠ 0
  /-- The changes since the entry. -/
  stage : Stage p H layout (gaps c.vm) sp c.thread depth I start first [] cost t.mem

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp : Word} {depth cost more : Nat}
  {c : Call} {start first : Memory} {t : State}

/-- A higher bound on the heap use. -/
theorem Failed.weaken (h : Failed p H I sp depth c start first cost t) (le : cost ≤ more) :
    Failed p H I sp depth c start first more t :=
  { h with stage := h.stage.weaken le }

end BtcLean.Impl.ISA.X86.Multisig
