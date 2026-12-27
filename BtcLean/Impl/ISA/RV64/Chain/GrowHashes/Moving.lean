import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.GrowHashes.Growing
import BtcLean.Impl.ISA.RV64.Chain.GrowHashes.Saved
import BtcLean.Impl.ISA.RV64.Chain.HashPairs
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
  # The type `Moving`

  This type belongs to `GrowHashes.lean`:
  appending to a full row of hashes in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The function has stored the new hash and copied `i` of the old ones. The
memory was `start` before that. -/
structure Moving (p : Permissions) (lib : Library) (cell v b c : Word) (n cap : Nat)
    (r : Nat → Word) (start : Memory) (i : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell v b cap r heap
  /-- The registers that keep their values. -/
  regs : Growing cell v b n r u
  /-- Only the new block and the stack have changed. -/
  old : Changes [(c, 64 * n), (r 2 - 4208#64, 4208)] start heap
  /-- The copied hashes. -/
  copied : Copy start heap c b (32 * i)
  /-- The new hash. -/
  last : Copy start heap (c + BitVec.ofNat 64 (32 * n)) (r 12) 32
  /-- The next place in the new block. -/
  u8 : u 8 = c + BitVec.ofNat 64 (32 * i)
  /-- The next old hash. -/
  u9 : u 9 = b + BitVec.ofNat 64 (32 * i)
  /-- The place of the new hash. -/
  u18 : u 18 = c + BitVec.ofNat 64 (32 * n)
  /-- The end of the new block. -/
  u19 : u 19 = c + BitVec.ofNat 64 (64 * n)
  /-- The new block. -/
  u24 : u 24 = c

end BtcLean.Impl.ISA.RV64.Chain
