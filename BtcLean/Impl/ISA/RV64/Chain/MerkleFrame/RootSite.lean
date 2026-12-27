import BtcLean.Impl.ISA.RV64.Chain.GrowHashes

/-!
  # The type `RootSite`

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

/-- What the caller provides. The vector at `v` holds `n` hashes in a block for
`cap` hashes at `b`. The register A2 is null or leads to the byte for the
flag. -/
structure RootSite (p : Permissions) (H : Heap (Data p)) (v b : Word) (n cap : Nat)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4320#64, 4320)
  /-- The vector object. -/
  vector : Owned p.readable p.writable 8 (v, 24)
  /-- The place of the result. -/
  result : Owned p.readable p.writable 1 (r 10, 32)
  /-- The place of the flag. -/
  flag : r 12 = 0#64 ∨ Owned p.readable p.writable 1 (r 12, 1) ∧ H.Owned m (r 12) 1 ∧
    Apart (r 2 - 4320#64, 4320) (r 12, 1) ∧ Apart (v, 24) (r 12, 1) ∧ Apart (r 10, 32) (r 12, 1) ∧
    Apart (b, 32 * cap) (r 12, 1)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4320#64) 4320
  /-- So is the object. -/
  vectorTaken : H.Owned m v 24
  /-- So is the place of the result. -/
  resultTaken : H.Owned m (r 10) 32
  /-- The ranges are apart. -/
  one : Apart (r 2 - 4320#64, 4320) (v, 24)
  /-- The same for the block. -/
  two : Apart (r 2 - 4320#64, 4320) (b, 32 * cap)
  /-- The same for the object and the block. -/
  three : Apart (v, 24) (b, 32 * cap)
  /-- The same for the result. -/
  four : Apart (r 2 - 4320#64, 4320) (r 10, 32)
  /-- See above. -/
  five : Apart (v, 24) (r 10, 32)
  /-- See above. -/
  six : Apart (b, 32 * cap) (r 10, 32)
  /-- A block for twice as many hashes is not too large. -/
  small : 64 * n ≤ largeLimit
  /-- The function gets the vector. -/
  r11 : r 11 = v

end BtcLean.Impl.ISA.RV64.Chain
