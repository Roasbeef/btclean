import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.RV64.EngineHeaders
import BtcLean.Impl.ISA.StackPush

/-!
  # The result of OP_HASH160 on RV64

  The opcode replaces the top item by a slice of a new 20-byte array. This
  module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory `heap` after the opcode ran on the item `bytes` at depth `d` of
the memory `m`. The digest is at `ptr`. -/
structure Hashed (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm main ptr : Word) (bytes : List UInt8) (d spent : Nat) (m heap : Memory) : Prop where
  /-- The inputs and the frame. -/
  frame : GoFrame p H a g I m heap
  /-- The heap calls take at most `spent` from the room. -/
  grown : H.Grown spent m heap
  /-- The new array. -/
  object : GoOwned p H a I ptr 20 heap
  /-- It was free before the call. -/
  fresh : ∀ i, i < 20 → ¬H.live m (ptr + word i)
  /-- It holds the digest. -/
  digest : ∀ i, i < 20 → heap (ptr + word i) = ((BtcLean.Hash160.hash160 bytes).getD i 0).toBitVec
  /-- The stack is as deep as before. -/
  header : SliceAt heap (vm + 288) main (word (d + 1)) 1003
  /-- The top item is the digest. -/
  item : SliceAt heap (StackPush.slot main d) ptr 20 20
  /-- The return address of the dispatcher is unchanged. -/
  link : readLE heap (a.sp + word 112) 8 = readLE m (a.sp + word 112) 8
  /-- Other bytes in use outside the area are unchanged. -/
  rest : ∀ x, H.Safe a.sp m x → 296 ≤ (x - (a.sp - word 136)).toNat →
    8 ≤ (x - (vm + 296)).toNat → 24 ≤ (x - StackPush.slot main d).toNat → heap x = m x

end BtcLean.Impl.ISA.RV64.ScriptHash
