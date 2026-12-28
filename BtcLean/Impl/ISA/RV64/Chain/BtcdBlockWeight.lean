import BtcLean.Impl.ISA.RV64.Chain.BtcdTxSize
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockAt

/-!
  # The weight of a block in btcd on RV64

  GetBlockWeight computes the size of the block without witnesses and with
  them. Each size is a loop over the transactions.

  Checked claims:
  * `leads_blockBaseSize` and `leads_blockSize`: the results are the lengths
    of the two serializations.
  * `leads_blockWeight`: the result is `Block.weight`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules BtcLean.Serialize

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The loop over the transactions adds their sizes without witnesses to
register 6. -/
theorem leads_strippedSizes {post : Btcd.RiscV.State → Prop} {A : Activation} {sp back : Word}
    {n : Nat} (small : n < 2 ^ 63) (xs : List Tx)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 48))
    (code : Linked G.p BtcdSizesRV64.image m)
    (now : Now G S A sp G.deep [(sp, 48)] [(sp, 48)] [] 0 m)
    (link : readLE m sp 8 = back) (slot : readLE m (sp + 32#64) 8 = BitVec.ofNat 64 n)
    {i t : Nat} (count : i + xs.length = n) (top : r 2 = sp) (thread : r 27 = G.thread)
    (len : r 5 = BitVec.ofNat 64 n) (index : r 8 = BitVec.ofNat 64 i)
    (total : r 6 = BitVec.ofNat 64 t) (rows : Pointers G S (TxAt G S) (r 7) xs)
    (next : ∀ q heap, q 6 = BitVec.ofNat 64 (t + (xs.map Tx.strippedSize).sum) → q 2 = sp →
      q 27 = G.thread → Now G S A sp G.deep [(sp, 48)] [(sp, 48)] [] 0 heap →
      Linked G.p BtcdSizesRV64.image heap → readLE heap sp 8 = back →
      Leads G.p G.lib ⟨0x2a6054#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2a6050#64, r, m⟩ post := by
  induction xs generalizing r m i t with
  | nil =>
    have still := now.world.still
    go_run
    rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by simpa using count.ge))]
    exact next r m (by simpa using total) top thread now code link
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have still := now.world.still
    have skirts := now.skirts
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    go_run
    go_call leads_txBaseSize with q heap size
    go_run 128
    refine ih code now (by simp only [readMemory]) (by simp only [readMemory])
      (i := i + 1) (t := t + x.strippedSize) (by omega) (by go_word) (by go_word) (by go_word)
      (by go_word) (by go_word) (by simpa only [↓readPut, readKnown] using rest)
      (fun u heap done => next u heap ?_)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- SerializeSizeStripped returns the size of the block without witnesses. -/
theorem leads_blockBaseSize (code : Linked G.p BtcdSizesRV64.image m) {b : BtcLean.Block}
    (ready : Ready G S r m [] [] (G.deep + 48) 0)
    (at_ : BlockAt G S (r 10) b) :
    Leads G.p G.lib ⟨btcdRV64BlockBaseSizeBase, r, m⟩
      (Returned G ⟨btcdRV64BlockBaseSizeBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 b.strippedSize) := by
  have shown := at_.shown
  have own := at_.own
  have len := at_.count.len
  have lt := at_.count.small
  simp only [BitVec.add_assoc, addLiterals] at len
  go_start 48
  go_run 36
  go_width 78 6 b.txs.val.length [1, 2, 5, 10, 27] with u one
  go_run 128
  refine leads_strippedSizes lt b.txs.val frame code (back := r 1) (now.stores (by region))
    (by simp only [readMemory]) (by simp only [readMemory]) (i := 0)
    (t := width b.txs.val.length + 80) (by omega) (by go_word) (by go_word) (by go_word)
    (by go_word) (by go_word) (by simpa only [↓readPut, readKnown] using at_.txs)
    fun q heap done top thread now code link => ?_
  go_run
  go_return
  rw [block_strippedSize]
  go_word

set_option maxRecDepth 65536 in
/-- The loop over the transactions adds their full sizes to register 6. -/
theorem leads_fullSizes {post : Btcd.RiscV.State → Prop} {A : Activation} {sp back : Word}
    {n : Nat} (small : n < 2 ^ 63) (xs : List Tx)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 48))
    (code : Linked G.p BtcdSizesRV64.image m)
    (now : Now G S A sp (G.deep + 16) [(sp, 48)] [(sp, 48)] [] 0 m)
    (link : readLE m sp 8 = back) (slot : readLE m (sp + 32#64) 8 = BitVec.ofNat 64 n)
    {i t : Nat} (count : i + xs.length = n) (top : r 2 = sp) (thread : r 27 = G.thread)
    (len : r 5 = BitVec.ofNat 64 n) (index : r 8 = BitVec.ofNat 64 i)
    (total : r 6 = BitVec.ofNat 64 t) (rows : Pointers G S (TxAt G S) (r 7) xs)
    (next : ∀ q heap, q 6 = BitVec.ofNat 64 (t + (xs.map fun tx => (Codec.encode tx).length).sum) →
      q 2 = sp → q 27 = G.thread → Now G S A sp (G.deep + 16) [(sp, 48)] [(sp, 48)] [] 0 heap →
      Linked G.p BtcdSizesRV64.image heap → readLE heap sp 8 = back →
      Leads G.p G.lib ⟨0x2a5fc4#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2a5fc0#64, r, m⟩ post := by
  induction xs generalizing r m i t with
  | nil =>
    have still := now.world.still
    go_run
    rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by simpa using count.ge))]
    exact next r m (by simpa using total) top thread now code link
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have still := now.world.still
    have skirts := now.skirts
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    go_run
    go_call leads_txSize with q heap size
    go_run 128
    refine ih code now (by simp only [readMemory]) (by simp only [readMemory])
      (i := i + 1) (t := t + (Codec.encode x).length) (by omega) (by go_word) (by go_word)
      (by go_word) (by go_word) (by go_word) (by simpa only [↓readPut, readKnown] using rest)
      (fun u heap done => next u heap ?_)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- SerializeSize returns the size of the block. -/
theorem leads_blockSize (code : Linked G.p BtcdSizesRV64.image m) {b : BtcLean.Block}
    (ready : Ready G S r m [] [] (G.deep + 64) 0)
    (at_ : BlockAt G S (r 10) b) :
    Leads G.p G.lib ⟨btcdRV64BlockSizeBase, r, m⟩
      (Returned G ⟨btcdRV64BlockSizeBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 b.size) := by
  have shown := at_.shown
  have own := at_.own
  have len := at_.count.len
  have lt := at_.count.small
  simp only [BitVec.add_assoc, addLiterals] at len
  go_start 48
  go_run 36
  go_width 78 6 b.txs.val.length [1, 2, 5, 10, 27] with u one
  go_run 128
  refine leads_fullSizes lt b.txs.val frame code (back := r 1) (now.stores (by region))
    (by simp only [readMemory]) (by simp only [readMemory]) (i := 0)
    (t := width b.txs.val.length + 80) (by omega) (by go_word) (by go_word) (by go_word)
    (by go_word) (by go_word) (by simpa only [↓readPut, readKnown] using at_.txs)
    fun q heap done top thread now code link => ?_
  go_run
  go_return
  rw [block_size]
  go_word


set_option maxRecDepth 65536 in
/-- GetBlockWeight returns the weight of the block. -/
theorem leads_blockWeight (code : Linked G.p BtcdSizesRV64.image m) {b : BtcLean.Block}
    (ready : Ready G S r m [] [] (G.deep + 96) 0)
    (shown : Shown G.p.readable 8 (r 10, 8)) (own : Within S.I (r 10, 8))
    (at_ : BlockAt G S (S.data (r 10)) b) :
    Leads G.p G.lib ⟨btcdRV64BlockWeightBase, r, m⟩
      (Returned G ⟨btcdRV64BlockWeightBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 b.weight) := by
  go_start 32
  go_run
  go_call leads_blockBaseSize with q heap base
  go_run
  go_call leads_blockSize with u heap size
  go_run
  go_return
  rw [Block.weight, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm]

end BtcLean.Impl.ISA.RV64.Chain
