import BtcLean.Impl.ISA.RV64.Chain.GrowHashes

/-!
  # The type `Row`

  This type belongs to `MerkleFrame.lean`:
  the state of Core's merkle computation on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The vector at `v` holds the hashes `xs` in a block for `cap` hashes at
`b`. -/
structure Row (p : Permissions) (H : Heap (Data p)) (v b : Word) (cap : Nat) (xs : List Hash256)
    (m : Memory) : Prop where
  /-- The first field. -/
  first : readLE m v 8 = b
  /-- The second field. -/
  last : readLE m (v + 8#64) 8 = b + BitVec.ofNat 64 (32 * xs.length)
  /-- The third field. -/
  full : readLE m (v + 16#64) 8 = b + BitVec.ofNat 64 (32 * cap)
  /-- The program may use the block. -/
  own : Owned p.readable p.writable 16 (b, 32 * cap)
  /-- It does not wrap around the address space. -/
  wrap : b.toNat + 32 * cap < 2 ^ 64
  /-- Room for hashes means that there is a block. -/
  live : 0 < cap → b ≠ 0#64 ∧ H.block m b (32 * cap)
  /-- The hashes fit the block. -/
  fit : xs.length ≤ cap
  /-- The hashes. -/
  row : Hashes b xs m

end BtcLean.Impl.ISA.RV64.Chain
