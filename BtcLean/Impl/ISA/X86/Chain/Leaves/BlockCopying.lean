import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame
import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.Leaves.LeavesRegs
import BtcLean.Impl.ISA.X86.Chain.SetFrame.InsertSaved

/-!
  # The type `BlockCopying`

  This type belongs to `BlockLeaves.lean`:
  Core's `BlockMerkleRoot` on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Hashes Rows TxRefAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The copy loop has done the transactions `xs` and still has `ys`. -/
structure BlockCopying (p : Permissions) (fs b c : Word) (r : Nat → Word) (m start : Memory)
    (xs ys : List Tx) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The registers that the loop does not change. -/
  regs : LeavesRegs c (xs.length + ys.length) r u
  /-- The record of the next transaction. -/
  u0 : u 0 = b + BitVec.ofNat 64 (16 * xs.length)
  /-- The end of the records. -/
  u6 : u 6 = b + BitVec.ofNat 64 (16 * (xs.length + ys.length))
  /-- The place for the next hash. -/
  u2 : u 2 = c + BitVec.ofNat 64 (32 * xs.length)
  /-- The hashes. -/
  row : Hashes c (xs.map Tx.txid) heap
  /-- The records. -/
  rows : Rows (user p) (TxRefAt (user p)) 16 (b + BitVec.ofNat 64 (16 * xs.length)) ys heap
  /-- The changes of the loop. -/
  changes : Changes [(c, 32 * (xs.length + ys.length))] start heap

end BtcLean.Impl.ISA.X86.Chain
