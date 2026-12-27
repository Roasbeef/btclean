import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdRootCalc

/-!
  # The merkle root in btcd's checkBlockSanity on RV64

  Checked claims:
  * `leads_sanityRoot`: the function compares the merkle root of the ids with
    the one in the header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory}

/-- Two ranges are equal when they have the same bytes. -/
theorem bytes_equal {x y : Word} {xs ys : List UInt8} {n : Nat} (one : Symbolic.Bytes m x xs)
    (two : Symbolic.Bytes m y ys) (len : xs.length = n) (len' : ys.length = n) :
    (∀ i < n, m (x + BitVec.ofNat 64 i) = m (y + BitVec.ofNat 64 i)) ↔ xs = ys := by
  constructor
  · intro same
    refine List.ext_getElem (len.trans len'.symm) fun i lt lt' => UInt8.toBitVec_inj.mp ?_
    rw [← one i lt, ← two i lt', same i (len ▸ lt)]
  · rintro rfl i lt
    rw [one i (len.symm ▸ lt), two i (len.symm ▸ lt)]

/-- `memequal` compares a hash of the input with one in the frame. -/
theorem leads_equalHash (lib : BlockLibrary G) {x y : List UInt8}
    (ready : Ready G S r m [] [(r 11, 32)] G.deep 0) (size : r 12 = 32#64)
    (one : Text G S (r 10) x) (shown : Shown G.p.readable 1 (r 11, 32))
    (two : Symbolic.Bytes m (r 11) y) (len : x.length = 32) (len' : y.length = 32) :
    Leads G.p G.lib ⟨0x12570#64, r, m⟩
      (Returned G ⟨0x12570#64, r, m⟩ [] 0 fun q _ => q 10 = if x = y then 1#64 else 0#64) := by
  have still := ready.world.still
  have own : Within S.I (r 10, 32) := len ▸ one.own
  have eq := bytes_equal (one.bytes still) two len len'
  simp only [← eq]
  refine lib.memequal S r m 32 { ready with
    separate := trivial
    shown := List.forall_mem_cons.mpr ⟨(ready.inputs (l' := [(r 10, 32)]) ?_).shown _ (.head _),
      ready.shown⟩ } size (by decide) (len ▸ one.shown) shown
  exact fun s mem => List.mem_singleton.mp mem ▸ own

set_option maxRecDepth 65536 in
/-- The function goes on at `0x2f4e00` if the roots differ and otherwise at
`0x2f4d88`. -/
theorem leads_sanityRoot {post : Btcd.RiscV.State → Prop} (rt : Runtime G) (lib : BlockLibrary G)
    (msg_ : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S) (table : LenTable G)
    (room : SanityRoom G c) {b : BtcLean.Block} (box : BlockBoxAt G S (c.r 10) b)
    (txs : c.txs = b.txs.val) (at_bs : ∀ i < c.txs.length,
      c.bs[i]? = some (S.data (S.data (c.r 10 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (pos : 0 < c.txs.length) (few : c.txs.length < 2 ^ 62)
    (short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32)
    (st : SanityState G S c more (calcCost G c.txs + e) r m)
    (slots_ : SanitySlots c (S.data (c.r 10 + 72#64)) m)
    (bad : Merkle.root (c.txs.map Tx.txid) ≠ b.header.merkleRoot → ∀ more q heap,
      SanityState G S c more e q heap →
      readLE heap (c.sp + 432#64) 8 = S.data (c.r 10) + 36#64 →
      Leads G.p G.lib ⟨0x2f4e00#64, q, heap⟩ post)
    (good : Merkle.root (c.txs.map Tx.txid) = b.header.merkleRoot → ∀ more q heap,
      SanityState G S c more e q heap → SanitySlots c (S.data (c.r 10 + 72#64)) heap →
      Leads G.p G.lib ⟨0x2f4d88#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f4d0e#64, r, m⟩ post := by
  obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
    self, msg⟩ := st
  obtain ⟨one_slot, two_slot⟩ := slots_
  have frame := room.frame
  have args := room.args
  have still := now.world.still
  have skirts := now.skirts
  have shownb := box.msg.shown
  have ownb := box.msg.own
  have root := box.msg.header.root
  have items := box.txs
  rw [← txs] at items
  go_run
  go_boxes leads_blockTransactions (b := b) with q heap ⟨at10, at11, cap, at12, fit, small⟩
  rw [← txs] at at11
  go_run
  refine (fun call => call _ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
    (by tx_fact)) (?_ : ∀ u : Nat → Word, u 1 = 0x2f4d1c#64 → u 2 = c.sp → u 27 = G.thread →
      u 10 = S.data (c.r 10 + 72#64) → u 11 = BitVec.ofNat 64 c.txs.length → u 13 = 0#64 →
      Leads G.p G.lib ⟨btcdRV64MerkleRootBase, u, _⟩ post)
  intro u ret top thread at10 at11 at13
  refine leads_boxCall (ws := [(u 2 + 8#64, 64)]) (d := G.deep + 504)
    (cost := calcCost G c.txs) (out := fun _ _ heap => Symbolic.Bytes heap (u 2 + 8#64)
      (Merkle.root (leaves false c.txs)).bytes) now boxes (fun ready => ?_) .refl (by region)
    (by rw [ret]; decide) top thread (by omega) (by rw [top]; region) (by rw [top]; region)
    (List.pairwise_singleton _ _) (by omega) ?_
  · exact leads_calcMerkleRoot (witness := false) rt msg_ types types' table jumps merkle sizes
      ready (by rw [top]; region) (at10 ▸ items) (at10 ▸ at_bs) at11 at13 pos few short boxes.caches
  rw [top, ret]
  · intro new q heap top thread was now still spares ⟨boxes, value⟩ frozen
    rv_transport frozen
    replace skirts := now.skirts
    rw [leaves_ids] at value
    go_run 910
    go_copy heap
    replace value : Symbolic.Bytes heap (c.sp + 72#64)
        (Merkle.root (c.txs.map Tx.txid)).bytes := value.copy (Hash256.length_val _).le copy
    clear copy
    go_run
    go_boxes leads_equalHash (x := b.header.merkleRoot.bytes)
      (y := (Merkle.root (c.txs.map Tx.txid)).bytes) lib with v heap same
    · exact value.same (n := 32) (Hash256.length_val _) (by region)
    · exact Hash256.length_val _
    · exact Hash256.length_val _
    by_cases eq : b.header.merkleRoot.bytes = (Merkle.root (c.txs.map Tx.txid)).bytes
    · rw [ite_eq_left eq] at same
      go_run 1008
      exact good (Subtype.ext eq.symm) _ _ _ (by sanity_state) ⟨by tx_fact, by tx_fact⟩
    · rw [ite_eq_right eq] at same
      go_run 1128
      exact bad (fun all => eq (by rw [all])) _ _ _ (by sanity_state) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain
