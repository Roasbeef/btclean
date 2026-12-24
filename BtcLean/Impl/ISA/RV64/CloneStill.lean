import BtcLean.Impl.ISA.RV64.GoTable
import BtcLean.Impl.ISA.RV64.ShallowCopy

/-!
  # The steps of one RV64 shallowCopyTx call

  The call writes to its frame and to new blocks, and it allocates. This
  module states what all these steps have in common.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the steps of the call did to the memory since the entry. -/
structure Still (H : GoHeap) (c : Call) (spent : Nat) (m heap : Memory) : Prop where
  /-- At most this much was taken from the heap. -/
  grown : H.Grown spent m heap
  /-- Safe bytes outside the frame and the argument slot are unchanged. -/
  kept : ∀ x, H.Safe c.sp m x → 232 ≤ (x - c.sp).toNat → 8 ≤ (x - (c.sp + 240)).toNat →
    heap x = m x

end BtcLean.Impl.ISA.RV64.Clone
