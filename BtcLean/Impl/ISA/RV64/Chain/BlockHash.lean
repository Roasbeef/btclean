import BtcLean.Block.BlockHash
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.Hasher
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
  # The hash of a block header in Core on RV64

  `CBlockHeader::GetHash` hashes the six fields of a header one after the other
  and hashes the digest again.

  Checked claims:
  * `leads_blockHash`: the function stores the block hash of the header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize (Codec encodeBitVecLE_length)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {x : BlockHeader}

private theorem size_word (n : UInt32) : (Codec.encode n).length = 4 := encodeBitVecLE_length 4 _

/-- The message is short. -/
local macro "fits" : tactic => `(tactic|
  (simp only [List.length_append, List.length_nil, size_word, Hash256.length_val]; decide))

/-- The places of a call of the hasher. -/
local macro "site" : tactic => `(tactic| (constructor <;> rv_side))

/-- A change apart from the hasher. -/
local macro "away" : tactic => `(tactic| (simp only [↓readPut]; region))

/-- A field that was copied to the stack. -/
local macro "word" : tactic => `(tactic| (rv_fact; rw [BitVec.ushiftRight_zero, narrow_signed]))

set_option maxRecDepth 65536 in
/-- `CBlockHeader::GetHash` stores the hash of the header A1 at A0. -/
theorem leads_blockHash (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (cover : lib.Covers (CoreSha.library p)) (hasher : Linked p hasherImage m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (header : HeaderAt p (r 11) x m) (dst : Owned p.readable p.writable 8 (r 10, 32))
    (gap : Apart (r 2 - 4272#64, 4272) (r 10, 32)) :
    Leads p lib ⟨coreRV64BlockHashBase, r, m⟩
      (Returned ⟨coreRV64BlockHashBase, r, m⟩ [(r 10, 32), (r 2 - 4272#64, 4272)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) x.hash.bytes heap) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨⟨shown, fixed⟩, version, _, _, time, bits, nonce⟩ := header
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasher cover hasher (site := by site) with q heap changes prior
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 2 - 176#64, 4)]) (by rv_fact) (by away))
    (text := spells_number (x := x.version) (by word)) (length := size_word _) (small := by fits)
    with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 4) (prior := prior)
    (text := header.previous) 
    (length := x.prevBlockHash.length_val) (small := by fits)
    with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 4) (prior := prior)
    (text := header.root) 
    (length := x.merkleRoot.length_val) (small := by fits)
    with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 2 - 172#64, 4)]) (by rv_fact) (by away))
    (text := spells_number (x := x.time) (by word)) (length := size_word _) (small := by fits)
    with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 2 - 168#64, 4)]) (by rv_fact) (by away))
    (text := spells_number (x := x.bits) (by word)) (length := size_word _) (small := by fits)
    with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 4)
    (prior := buffered_across prior (rs := [(r 2 - 164#64, 4)]) (by rv_fact) (by away))
    (text := spells_number (x := x.nonce) (by word)) (length := size_word _) (small := by fits)
    with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .blockHash
  rv_run code'
  rv_call leads_clear bytes (n := 32) (be := 8) with q heap changes zeros
  have prior := buffered_across prior changes (by region)
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherFinalize cover hasher (site := by site) (al := 8) (prior := prior)
    with q heap changes digest
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherReset cover hasher (site := by site) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have digest := spells_across digest changes (Sha256.sha256_length _) (by region)
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 8)
    (prior := by simp only [↓readPut]; exact prior) (text := digest)
    (length := Sha256.sha256_length _) (small := by decide) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have code' := code .blockHash
  rv_run code'
  rv_call leads_hasherFinalize cover hasher (site := by site) (al := 8)
    (prior := by simp only [↓readPut]; exact prior) with q heap changes digest
  have code' := code .blockHash
  rv_run code'
  rv_run code'
  rv_return
  refine ⟨by rv_fact, ?_⟩
  have message : x.hash.bytes = Sha256.sha256 ([] ++ Sha256.sha256 ([] ++ Codec.encode x.version ++
      x.prevBlockHash.val ++ x.merkleRoot.val ++ Codec.encode x.time ++ Codec.encode x.bits ++
      Codec.encode x.nonce)) := by
    simp only [List.nil_append, List.append_assoc]
    rfl
  rw [message]
  exact digest

end BtcLean.Impl.ISA.RV64.Chain
