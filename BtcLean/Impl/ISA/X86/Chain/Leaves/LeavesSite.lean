import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves.BlockSite
import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.CallView
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The type `LeavesSite`

  This type belongs to `Leaves.lean`:
  a new vector with the leaves of a merkle tree on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (BlockSite)
open Wide

/-- What the caller of a merkle root function provides. RDI is the place of the root, RSI the
block and RDX the place of the flag or null. The function uses `size` bytes for the stack, up
to and including the return address. -/
structure LeavesSite (p : Permissions) (H : Heap (UserData p)) (size : Nat) (txs : List Tx)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The arguments and the stack. -/
  view : BlockSite (user p) H size txs (callView r) m

end BtcLean.Impl.ISA.X86.Chain
