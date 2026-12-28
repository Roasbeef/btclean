import BtcLean.Impl.ISA.RV64.Chain.Go.EqualBytes
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.BtcdRootCalc
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls

/-!
  # The merkle root in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_sanityRoot`: the function computes the merkle root of the ids and
    compares it with the header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Text)
open BtcLean.Impl.ISA.RV64.Chain (bytes_equal)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory} {fs : Word} {f : Flags}

/-- `memequal` compares a hash in the frame with one of the input. -/
theorem leads_equalHash (lib : BlockLibrary G) {x y : List UInt8}
    (ready : Ready G S r m [] [(r 3, 32)] G.deep 0) (size : r 1 = 32#64)
    (one : Text G.base S (r 0) x) (shown : Shown (reads G.p) 1 (r 3, 32))
    (two : Symbolic.Bytes m (r 3) y) (len : x.length = 32) (len' : y.length = 32) :
    Leads G.p G.lib ⟨0x4037a0#64, r, f, m, fs⟩
      (Returned G ⟨0x4037a0#64, r, f, m, fs⟩ [] 0 fun q _ =>
        (q 0).setWidth 8 = if x = y then 1#8 else 0#8) := by
  have still := ready.world.still
  have own : Within S.I (r 0, 32) := len ▸ one.own
  have eq := bytes_equal (one.bytes still) two len len'
  simp only [← eq]
  refine lib.memequal S r f m fs 32 { ready with
    separate := trivial
    shown := List.forall_mem_cons.mpr ⟨(ready.inputs (l' := [(r 0, 32)]) ?_).shown _ (.head _),
      ready.shown⟩ } size (by decide) (len ▸ one.shown) shown
  exact fun s mem => List.mem_singleton.mp mem ▸ own

set_option maxRecDepth 65536 in
/-- The function goes on at `0x7ca505` if the roots differ and otherwise at
`0x7ca48a`. -/
theorem leads_sanityRoot {post : State → Prop} (rt : Runtime G) (lib : BlockLibrary G)
    (mlib : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S)
    (room : SanityRoom G c) {b : BtcLean.Block} (box : BlockBoxAt G S (c.u 0) b)
    (txs_ : c.txs = b.txs.val) (at_bs : ∀ i < c.txs.length,
      c.bs[i]? = some (S.data (S.data (c.u 0 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (pos : 0 < c.txs.length) (few : c.txs.length < 2 ^ 62)
    (short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32)
    (st : SanityState G S c more (calcCost G c.txs + e) r m)
    (slots_ : SanitySlots c (S.data (c.u 0 + 72#64)) m)
    (bad : Merkle.root (c.txs.map Tx.txid) ≠ b.header.merkleRoot → ∀ more q g heap,
      SanityState G S c more e q heap →
      readLE heap (c.u 4 + 18446744073709551464#64) 8 = S.data (c.u 0) + 36#64 →
      Leads G.p G.lib ⟨0x7ca505#64, q, g, heap, fs⟩ post)
    (good : Merkle.root (c.txs.map Tx.txid) = b.header.merkleRoot → ∀ more q g heap,
      SanityState G S c more e q heap → SanitySlots c (S.data (c.u 0 + 72#64)) heap →
      Leads G.p G.lib ⟨0x7ca48a#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7ca43a#64, r, f, m, fs⟩ post := by
  sanity_open room st
  obtain ⟨one_slot, two_slot⟩ := slots_
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A, SanitySlots] at *
  have shownb : Shown (reads G.p) 8 _ := box.msg.shown
  have ownb := box.msg.own
  have root := box.msg.header.root
  have items := box.txs
  rw [← txs_] at items
  xgo_run
  xgo_boxes leads_blockTransactions (b := b) with q heap ⟨at0, at3, cap, at1, fit, small⟩
  rw [← txs_] at at3
  xgo_run
  refine (fun call => call _ (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xgo_side))
    (?_ : ∀ v : Nat → Word, v 4 = u 4 + 18446744073709551032#64 →
      v 5 = u 4 + 18446744073709551608#64 → v 14 = G.thread → v 46 = 0#64 → v 47 = 0#64 →
      v 0 = S.data (u 0 + 72#64) → v 3 = BitVec.ofNat 64 txs.length → v 7 = 0#64 → Forward v →
      Leads G.p G.lib ⟨btcdAMD64MerkleRootBase, v, _, _, fs⟩ post)
  intro v at4 at5 at14 at46 at47 at0 at3 at7 clear
  refine leads_boxCall (ws := [(v 4 + 8#64, 64)]) (d := G.deep + 520)
    (cost := calcCost G txs) (out := fun _ _ heap => Symbolic.Bytes heap (v 4 + 8#64)
      (Merkle.root (leaves false txs)).bytes) now boxes cells (fun ready => ?_)
    (by region) (by region) (by xgo_side) below (by region) (by rw [at4]; region) clear at46 at47
    at4 at14 (by omega) (by rw [at4]; region) (by rw [at4]; region) (List.pairwise_singleton _ _)
    (by omega) ?_
  · exact leads_calcMerkleRoot (witness := false) rt mlib types types' merkle sizes ready
      (by rw [at4]; region) (at0 ▸ items) (at0 ▸ at_bs) at3 (by rw [at7]; rfl) pos few short
      (boxes.stores now.able (by region) (by region)).caches
  rw [at4]
  intro new
  xgo_next q heap ⟨boxes, value⟩
  rw [leaves_ids] at value
  xgo_run
  xgo_boxes leads_equalHash (x := b.header.merkleRoot.bytes)
    (y := (Merkle.root (txs.map Tx.txid)).bytes) lib with v heap same
  · xgo_hash value with Hash256.length_val _
  · exact Hash256.length_val _
  · exact Hash256.length_val _
  by_cases eq : b.header.merkleRoot.bytes = (Merkle.root (txs.map Tx.txid)).bytes
  · rw [ite_eq_left eq] at same
    xgo_run
    rw [ite_eq_right (by rw [same]; decide)]
    exact good (Subtype.ext eq.symm) _ _ _ _ (by xsanity_state) ⟨by xtx_fact, by xtx_fact⟩
  · rw [ite_eq_right eq] at same
    xgo_run
    rw [ite_eq_left (by rw [same])]
    exact bad (fun all => eq (by rw [all])) _ _ _ _ (by xsanity_state) (by xtx_fact)

end BtcLean.Impl.ISA.X86.Chain
