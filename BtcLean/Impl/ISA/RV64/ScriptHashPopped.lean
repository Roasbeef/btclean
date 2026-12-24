import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.RV64.EngineHeaders
import BtcLean.Impl.ISA.StackPush

/-!
  # The memory while OP_EQUAL pops both operands on RV64

  The record relates the memory at the entry of the handler to a later memory
  before the push of the Boolean.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory `heap` when the handler that started at the memory `m` has left
`d` items on the stack. Heap calls took at most `cost` from the room. -/
structure Popped (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm main : Word) (d cost : Nat) (m heap : Memory) : Prop where
  /-- The inputs and the frame. -/
  frame : GoFrame p H a g I m heap
  /-- The cost of the heap calls. -/
  grown : H.Grown cost m heap
  /-- The remaining items. -/
  header : SliceAt heap (vm + 288) main (word d) 1003
  /-- The return address of the handler. -/
  back : readLE heap a.sp 8 = btcdRV64DispatchOpcodeBase + 1658
  /-- The saved engine pointer. -/
  engine : readLE heap (a.sp + 160) 8 = vm
  /-- The return address of the dispatcher is unchanged. -/
  link : readLE heap (a.sp + word 120) 8 = readLE m (a.sp + word 120) 8
  /-- Other bytes in use outside the area are unchanged. -/
  rest : ∀ x, H.Safe a.sp m x → 304 ≤ (x - (a.sp - word 136)).toNat →
    8 ≤ (x - (vm + 296)).toNat → heap x = m x

end BtcLean.Impl.ISA.RV64.ScriptHash
