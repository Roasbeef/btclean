import BtcLean.Impl.ISA.X86.CacheLoaded
import BtcLean.Impl.ISA.X86.CoreRipemd160.TransformCode
import BtcLean.Impl.ISA.X86.CoreSha1.TransformCode
import BtcLean.Impl.ISA.X86.CoreSha256.Program
import BtcLean.Impl.ISA.X86.CoreShortHash.Program
import BtcLean.Impl.ISA.X86.ThrowLoaded

/-!
  # The block functions of the hashes for the concrete memory on x86-64

  The loader of the P2SH proofs has the methods of the hash objects and the
  initial words. The caller supplies the block functions, the pointer to the
  one of SHA-256 and the tables of the padding at their linked addresses.

  Checked claims:
  * The parts do not overlap. Neither the loader nor the parts of an exception
    touch them.
  * `hashed_kept`: the parts leave the caller's own objects and the
    transaction alone.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)

set_option maxRecDepth 65536

variable {m : Memory} {x : Word}

/-- The segment with the bytes of a block function. -/
def codeSegment (c : CodeNumeral) : Segment :=
  ⟨BitVec.ofNat 64 c.base, c.size, fun i => BitVec.ofNat 8 (c.code >>> (8 * i))⟩

/-- The table of the padding: the byte 0x80 and 63 zeros. -/
def padBytes : Array (BitVec 8) := #[0x80] ++ Array.replicate 63 0

/-- The block functions of RIPEMD-160, SHA-1 and SHA-256. -/
def blockCodes : List CodeNumeral :=
  [CoreRipemd160.transformCode, CoreSha1.transformCode, CoreSha256.transformCode]

/-- The tables of the padding. Each of the three hashes has its own one. -/
def padTables : List Word :=
  [CoreShortHash.padTable .ripemd160, CoreShortHash.padTable .sha1, CoreSha256.padTable]

/-- The block functions and their data in the order of their addresses. -/
def hashParts : List Segment := blockCodes.map codeSegment ++
  padTables.map (.image · padBytes) ++ [.field CoreSha256.transformSlot 8660928]

/-- The caller's memory with these parts. -/
def hashed (m : Memory) : Memory := Segment.loadWith m hashParts

/-- The parts do not overlap. -/
theorem hashOrdered : Segment.ordered 0 hashParts = true := by decide +kernel

/-- Their addresses. -/
def hashRanges : List (Nat × Nat) :=
  hashParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

/-- The loader does not touch them. -/
theorem hashFree : Free hashRanges := by decide +kernel

/-- The parts of an exception and of the checker with a cache are elsewhere. -/
theorem hashAlone :
    throwParts.all (misses hashRanges) = true ∧ cachingParts.all (misses hashRanges) = true := by
  decide +kernel

/-- All parts lie among the linked images. -/
theorem hashPlace : ∀ s ∈ hashParts,
    0x50000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x1000000 := by decide +kernel

/-- The stack, the script objects and the transaction stay as they are. -/
theorem hashed_kept (away : x.toNat < 0x50000 ∨ 0x1000000 ≤ x.toNat) : hashed m x = m x :=
  Segment.outsideWith fun s listed => by
    have := hashPlace s listed
    rw [BitVec.toNat_sub]
    omega

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
