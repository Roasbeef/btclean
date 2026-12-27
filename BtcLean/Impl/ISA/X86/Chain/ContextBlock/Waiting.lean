import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The type `Waiting`

  This type belongs to `Enter.lean`:
  the start of ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Rows TxRefAt)
open Wide

/-- The registers in front of the transactions `txs`, whose pointers start at `a`. The cutoff
for the lock times is `t`. -/
structure Waiting (p : Permissions) (t : Nat) (a : Word) (txs : List Tx) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The next pointer. -/
  u13 : u 13 = a
  /-- The cutoff. -/
  u15 : u 15 = BitVec.ofNat 64 t
  /-- The end of the pointers. -/
  u14 : u 14 = a + BitVec.ofNat 64 (16 * txs.length)
  /-- The pointers do not wrap around the address space. -/
  room : a.toNat + 16 * txs.length < 2 ^ 63
  /-- The transactions. -/
  rows : Rows (user p) (TxRefAt (user p)) 16 a txs heap

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
