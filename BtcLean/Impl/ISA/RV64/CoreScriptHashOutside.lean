import BtcLean.Impl.ISA.RV64.CoreScriptHashLibrary

/-!
  # The outside functions of a P2SH spend on RV64

  The proofs of VerifyScript stop at six groups of functions and use only
  their contracts.

  Checked claims:
  * There are functions that meet all six contracts together.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data heapLibrary secpLibrary)

/-- The library meets the contract of every function that a P2SH spend calls. -/
structure Outside (p : Permissions) (H : Heap (Data p)) (lib : Library)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) : Prop where
  /-- The allocator. -/
  heap : lib.Covers (heapLibrary H)
  /-- The SHA-256 functions. -/
  sha : lib.Covers (CoreSha.library p)
  /-- The curve functions. -/
  secp : lib.Covers (secpLibrary p encode pair)
  /-- The RIPEMD-160 and SHA-1 functions. -/
  short : lib.Covers (CoreShortHash.library p)
  /-- The comparison of two byte ranges. -/
  compare : lib.Covers (compareLibrary p)
  /-- The test of a guard. -/
  guards : lib.Covers (guardLibrary p)

/-- With the slot allocator there is such a library. -/
theorem outside_exists {p : Permissions} (blank : Memory) {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    ∃ lib, Outside p (slotHeap (Data p) blank arena own) lib encode pair := by
  obtain ⟨lib, heap, sha, secp, short, compare, guards⟩ :=
    slotSpendLibrary_covers (blank := blank) (encode := encode) (pair := pair) own even low fit
  exact ⟨lib, heap, sha, secp, short, compare, guards⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
