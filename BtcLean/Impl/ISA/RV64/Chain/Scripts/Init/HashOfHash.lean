import BtcLean.Impl.ISA.BlockImages.CoreInitRV64
import BtcLean.Impl.ISA.RV64.Chain.Hasher
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # `SHA256Uint256` in Core on RV64

  Core hashes each of the single hashes of a transaction again for BIP143.

  Checked claims:
  * `leads_hashOfHash`: the function stores the SHA-256 of its 32 bytes at A0.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {bytes : List UInt8}

set_option maxRecDepth 65536 in
/-- `SHA256Uint256` stores the SHA-256 of the 32 bytes at A1 at A0. -/
theorem leads_hashOfHash (host : Host p lib cell m) (code : Linked p CoreInitRV64.image m)
    (cover : lib.Covers (CoreSha.library p)) (hasher : Linked p hasherImage m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4256#64, 4256))
    (text : Spells (r 11) bytes m) (length : bytes.length = 32)
    (src : Shown p.readable 8 (r 11, 32)) (dst : Owned p.readable p.writable 8 (r 10, 32))
    (gap : Apart (r 2 - 4256#64, 4256) (r 10, 32))
    (apart : Apart (r 2 - 4256#64, 4256) (r 11, 32)) (sep : Apart (r 10, 32) (r 11, 32)) :
    Leads p lib ⟨coreRV64HashOfHashBase, r, m⟩
      (Returned ⟨coreRV64HashOfHashBase, r, m⟩ [(r 10, 32), (r 2 - 4256#64, 4256)] fun _ heap =>
        Spells (r 10) (Sha256.sha256 bytes) heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, fns, null⟩ := host
  have code' := code .hashOfHash
  rv_run code'
  rv_call leads_clear fns (n := 32) (be := 8) with q heap changes zeros
  have kept : Changes [(r 10, 32), (r 2 - 4256#64, 4256)] m heap := by region
  have code' := code .hashOfHash
  rv_run code'
  rv_call leads_hasher cover hasher (site := by constructor <;> rv_side)
    with q heap changes prior
  have kept : Changes [(r 10, 32), (r 2 - 4256#64, 4256)] m heap := by region
  have code' := code .hashOfHash
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by constructor <;> rv_side) (al := 8)
    (prior := by simp only [↓readPut]; exact prior)
    (text := by simp only [↓readPut]; exact spells_across text kept length (by region))
    (length := length) (small := by decide) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have code' := code .hashOfHash
  rv_run code'
  rv_call leads_hasherFinalize cover hasher (site := by constructor <;> rv_side) (al := 8)
    (prior := by simp only [↓readPut]; exact prior) with q heap changes digest
  have code' := code .hashOfHash
  rv_run code'
  rv_run code'
  rv_return
  exact digest

end BtcLean.Impl.ISA.RV64.Chain
