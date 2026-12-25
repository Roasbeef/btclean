import BtcLean.Impl.ISA.X86.GoNarrow
import BtcLean.Impl.ISA.X86.MultisigPaused
import BtcLean.Impl.ISA.X86.OpCheckSigAnswer

/-!
  # The state after btcd's x86-64 opcodeCheckMultiSig has pushed its answer

  The opcode returns a nil error. The true item is a new byte array that holds
  one. The false item is the nil slice. The slot of the new item held the extra
  item before, so it is an input until the opcode writes it.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The three places outside its frame that the opcode writes: the length of the
main stack, the number of operations and the slot of the result. -/
abbrev written (c : Call) : List (Word × Nat) :=
  (StackPush.slot c.main c.below, 24) :: gaps c.vm

/-- The inputs outside the slot of the result. -/
abbrev Others (I : Word → Prop) (c : Call) : Word → Prop :=
  Rest I (StackPush.slot c.main c.below) 24

/-- The return of the opcode with the answer `bit` on top of the main stack. -/
structure Pushed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start first : Memory) (bit : Bool) (cost : Nat) (t : State) : Prop where
  /-- Execution is at the return address with the caller's stack. -/
  run : Runs c.back (sp + word 600) c.thread t
  /-- The returned error is nil. -/
  nil : t.regs 0 = 0 ∧ t.regs 3 = 0
  /-- The changes since the entry. -/
  stage : Stage p H layout (written c) sp c.thread depth (Others I c) start first [] cost t.mem
  /-- The result took the place of all operands. -/
  items : readLE t.mem (c.vm + 296) 8 = word (c.below + 1)
  /-- The keys count as operations. -/
  count : readLE t.mem (c.vm + 376) 8 = word (c.ops + c.keys.length)
  /-- The result. -/
  top : OpCheckSig.Pushed p H bit (StackPush.slot c.main c.below) first t.mem

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp : Word} {depth cost more : Nat}
  {c : Call} {start first : Memory} {t : State} {bit : Bool}

/-- A higher bound on the heap use. -/
theorem Pushed.weaken (h : Pushed p H I sp depth c start first bit cost t) (le : cost ≤ more) :
    Pushed p H I sp depth c start first bit more t :=
  { h with stage := h.stage.weaken le }

end BtcLean.Impl.ISA.X86.Multisig
