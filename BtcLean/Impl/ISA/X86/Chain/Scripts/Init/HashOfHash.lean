import BtcLean.Impl.ISA.BlockImages.CoreInitAMD64
import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # `SHA256Uint256` in Core on x86-64

  Core hashes each of the single hashes of a transaction again for BIP143.

  Checked claims:
  * `leads_hashOfHash`: the function stores the SHA-256 of its 32 bytes at RDI.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spells buffered_across spells_across)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {bytes : List UInt8}

set_option maxRecDepth 65536 in
/-- `SHA256Uint256` stores the SHA-256 of the 32 bytes at RSI at RDI. -/
theorem leads_hashOfHash (host : Host p lib fs) (code : Linked p CoreInitAMD64.image m)
    (cover : lib.Covers (CoreSha.library p)) (hasher : Linked p hasherImage m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4248#64, 4248))
    (top : Shown (reads p) 8 (r 4, 8)) (text : Spells (r 6) bytes m) (length : bytes.length = 32)
    (src : Shown (reads p) 8 (r 6, 32)) (dst : Owned (reads p) (writes p) 1 (r 7, 32))
    (gap : Apart (r 4 - 4248#64, 4256) (r 7, 32))
    (apart : Apart (r 4 - 4248#64, 4256) (r 6, 32)) (sep : Apart (r 7, 32) (r 6, 32)) :
    Leads p lib ⟨coreAMD64HashOfHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64HashOfHashBase, r, f, m, fs⟩
        [(r 7, 32), (r 4 - 4248#64, 4248)] fun q heap =>
          q 0 = r 7 ∧ Spells (r 7) (Sha256.sha256 bytes) heap) := by
  obtain ⟨guard, guardFixed, keep, _, null⟩ := host
  have code' := code .hashOfHash
  x_run code'
  x_call leads_hasher cover hasher (site := by constructor <;> x_side) with q heap changes prior
  have code' := code .hashOfHash
  x_run code'
  have kept : Changes [(r 7, 32), (r 4 - 4248#64, 4248)] m heap := by region
  x_call leads_hasherWrite cover hasher (site := by constructor <;> x_side) (al := 8)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(r 4 - 144#64, 8)]) (by region) (by region))
    (text := by
      simp only [↓readPut]
      exact spells_across text (rs := [(r 7, 32), (r 4 - 4248#64, 4248)]) (by region) length
        (by region))
    (length := length) (small := by decide) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have code' := code .hashOfHash
  x_run code'
  x_call leads_hasherFinalize cover hasher (site := by constructor <;> x_side) (al := 1)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(r 4 - 144#64, 8)]) (by region) (by region))
    with q heap changes digest
  have code' := code .hashOfHash
  x_run code'
  x_run code'
  x_return
  exact ⟨by x_fact, digest⟩

end BtcLean.Impl.ISA.X86.Chain
