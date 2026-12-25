import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.RV64.EngineHeaders
import BtcLean.Impl.ISA.StackPush

/-!
  # The result of OP_EQUAL on RV64

  The opcode replaces the two top items by a Boolean. Go represents true by a
  new one-byte array and false by the nil slice. This module contains no
  theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory `heap` after the opcode compared the items at depths `d` and
`d + 1` of the memory `m` with the result `bit`. -/
structure Equaled (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm main ptr : Word) (bit : Bool) (d : Nat) (m heap : Memory) : Prop where
  /-- The inputs and the frame. -/
  frame : GoFrame p H a g I m heap
  /-- The heap call takes at most one byte's charge from the room. -/
  grown : H.Grown (H.charge 1) m heap
  /-- A true result is a new byte with the value one. -/
  object : bit = true → GoOwned p H a I ptr 1 heap ∧ ¬H.live m ptr ∧ heap ptr = 1
  /-- The stack is one item shorter. -/
  header : SliceAt heap (vm + 288) main (word (d + 1)) 1003
  /-- The top item is the Boolean. -/
  item : SliceAt heap (StackPush.slot main d) ptr (word bit.toNat) (word bit.toNat)
  /-- The return address of the dispatcher is unchanged. -/
  link : readLE heap (a.sp + word 120) 8 = readLE m (a.sp + word 120) 8
  /-- Other bytes in use outside the area are unchanged. -/
  rest : ∀ x, H.Safe a.sp m x → 304 ≤ (x - (a.sp - word 136)).toNat →
    8 ≤ (x - (vm + 296)).toNat → 24 ≤ (x - StackPush.slot main d).toNat → heap x = m x

end BtcLean.Impl.ISA.RV64.ScriptHash
