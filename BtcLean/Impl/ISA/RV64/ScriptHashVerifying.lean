import BtcLean.Impl.ISA.RV64.ScriptHashLeft

/-!
  # The memory while OP_EQUALVERIFY checks the Boolean on RV64

  The record describes the memory after abstractVerify popped the Boolean. It
  contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory `heap` in the frame of abstractVerify, which starts at `a.sp`.
The opcode started at the memory `m` with the return address `ret`. -/
structure Verifying (p : Permissions) (H : GoHeap) (a : StackArea) (g ret op : Word)
    (I : Word → Prop) (vm main : Word) (d cost : Nat) (m heap : Memory) : Prop where
  /-- Changes since the entry. -/
  left : Left p H a g I vm main d cost m heap
  /-- Both operands are gone. -/
  header : SliceAt heap (vm + 288) main (word d) 1003
  /-- The return address of the opcode. -/
  back : readLE heap (a.sp + word 72) 8 = ret
  /-- The return address of abstractVerify. -/
  inner : readLE heap (a.sp + word 0) 8 = btcdRV64OpcodeEqualVerifyBase + 68
  /-- The record of the opcode. -/
  record : readLE heap (a.sp + word 80) 8 = op
  /-- The number of the error. -/
  code : readLE heap (a.sp + word 96) 8 = 21

end BtcLean.Impl.ISA.RV64.ScriptHash
