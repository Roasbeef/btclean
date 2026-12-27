import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame
import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.Leaves.WtxRegs
import BtcLean.Impl.ISA.X86.Chain.SetFrame.InsertSaved

/-!
  # The type `WtxCopying`

  This type belongs to `WitnessLeaves.lean`:
  Core's `BlockWitnessMerkleRoot` on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Hashes Rows TxRefAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The hash of the coinbase stays zero. The copy loop has done the other transactions `xs` and
still has `ys`. -/
structure WtxCopying (p : Permissions) (fs b c : Word) (r : Nat → Word) (m start : Memory)
    (xs ys : List Tx) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The place of the flag. -/
  flag : readLE heap (r 4 - 152#64) 8 = r 2
  /-- The registers that the loop does not change. -/
  regs : WtxRegs b c (xs.length + 1 + ys.length) r u
  /-- The number of leaves so far. -/
  u2 : u 2 = BitVec.ofNat 64 (xs.length + 1)
  /-- The size of the records that the loop has read. -/
  u0 : u 0 = BitVec.ofNat 64 (16 * xs.length)
  /-- The hashes. -/
  row : Hashes c (0 :: xs.map Tx.wtxid) heap
  /-- The records. -/
  rows : Rows (user p) (TxRefAt (user p)) 16 (b + BitVec.ofNat 64 (16 * (xs.length + 1))) ys heap
  /-- The changes of the loop. -/
  changes : Changes [(c, 32 * (xs.length + 1 + ys.length)), (r 4 - 4472#64, 4480)] start heap

end BtcLean.Impl.ISA.X86.Chain
