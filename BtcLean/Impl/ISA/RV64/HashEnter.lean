import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.GoEnter

/-!
  # The entry of a hash function that an opcode calls on RV64

  The five hash opcodes pass the removed item as a slice. This record describes
  the call. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of a hash function at `entry` on the byte list `bytes`.
The function may use `depth` bytes of stack below the caller. -/
structure HashEnter (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory) (entry : Word)
    (depth : Nat) (bytes : List UInt8) (s : State) : Prop where
  /-- Execution is at the entry. -/
  pc : s.pc = entry
  /-- The return link is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The stack has room, and the inputs of the caller lie elsewhere. -/
  frame : GoFrame p H ⟨s.regs 2, depth, 64⟩ (s.regs 27) I start s.mem
  /-- The bytes can be read, and no runtime call moves them. -/
  source : Source p H ⟨s.regs 2, depth, 64⟩ s.mem (s.regs 10) bytes.length
  /-- The memory holds the list. -/
  contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 10 + word i) = bytes[i].toBitVec
  /-- The slice has the length of the list and a legal capacity. -/
  size : s.regs 11 = word bytes.length ∧ bytes.length ≤ (s.regs 12).toNat ∧
    (s.regs 12).toNat < 2 ^ 63
  /-- The item is within the element limit. -/
  small : bytes.length ≤ 520

end BtcLean.Impl.ISA.RV64
