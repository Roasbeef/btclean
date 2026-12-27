import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Site

/-!
  # The loop over the lock times in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers in front of the transactions `txs`, whose pointers start at `a`. The cutoff
for the lock times is `t`. -/
structure Waiting (p : Permissions) (t : Nat) (a : Word) (txs : List Tx) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The next pointer. -/
  u22 : u 22 = a
  /-- The cutoff. -/
  u23 : u 23 = BitVec.ofNat 64 t
  /-- The end of the pointers. -/
  u24 : u 24 = a + BitVec.ofNat 64 (16 * txs.length)
  /-- The pointers do not wrap around the address space. -/
  room : a.toNat + 16 * txs.length < 2 ^ 63
  /-- The transactions. -/
  rows : Rows p (TxRefAt p) 16 a txs heap

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
