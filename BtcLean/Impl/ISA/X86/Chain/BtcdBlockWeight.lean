import BtcLean.Impl.ISA.RV64.Chain.Go.BlockAt
import BtcLean.Impl.ISA.X86.Chain.BtcdTxSize
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The sizes and the weight of a block in btcd on x86-64

  The two size functions of a block call the size function of each transaction
  in a loop. GetBlockWeight combines the two sizes.

  Checked claims:
  * `leads_blockBaseSize`, `leads_blockSize`: the results are the sizes of the
    block without and with witnesses.
  * `leads_blockWeight`: the result is the weight of the consensus rules.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers TxAt BlockAt Now count_lt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop over the transactions adds their sizes without witnesses to RDX. -/
theorem leads_strippedSizes {post : State → Prop} {r₀ : Nat → Word} {m₀ : Memory} {n : Nat}
    (small : n < 2 ^ 63) (xs : List Tx) (code : Linked G.p BtcdSizesAMD64.image m)
    (ready : Ready G S r₀ m₀ [] [] (G.deep + 56) 0)
    (now : Now G.base S ⟨r₀ 4, [], 0, m₀⟩ (r₀ 4 + 18446744073709551560#64) (G.deep)
      [(r₀ 4 + 18446744073709551560#64, 56)]
      [(r₀ 4 + 18446744073709551560#64, 56), (r₀ 4, 8)] [] 0 m)
    (mid : Midway G 48 r₀ m₀ r m) {d : Word}
    (slot : readLE m (r₀ 4 + 18446744073709551592#64) 8 = BitVec.ofNat 64 n)
    (slot' : readLE m (r₀ 4 + 18446744073709551600#64) 8 = d)
    {i t : Nat} (count : i + xs.length = n) (len : r 1 = BitVec.ofNat 64 n) (base : r 3 = d)
    (index : r 0 = BitVec.ofNat 64 i) (total : r 2 = BitVec.ofNat 64 t)
    (rows : Pointers G.base S (TxAt G.base S) (d + BitVec.ofNat 64 i <<< 3) xs)
    (next : ∀ q g heap, q 2 = BitVec.ofNat 64 (t + (xs.map Tx.strippedSize).sum) →
      Midway G 48 r₀ m₀ q heap →
      Now G.base S ⟨r₀ 4, [], 0, m₀⟩ (r₀ 4 + 18446744073709551560#64) (G.deep)
        [(r₀ 4 + 18446744073709551560#64, 56)]
        [(r₀ 4 + 18446744073709551560#64, 56), (r₀ 4, 8)] [] 0 heap →
      Linked G.p BtcdSizesAMD64.image heap →
      Leads G.p G.lib ⟨0x75e83a#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x75e835#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f m i t with
  | nil =>
    xgo_resume 48
    xgo_run
    rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by simpa using count.ge))]
    exact next r _ m (by simpa using total) mid now code
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    rw [List.length_cons] at count
    xgo_resume 48
    xgo_run
    rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    xgo_run
    xgo_call leads_txBaseSize with q heap size
    xgo_run 149
    refine ih code now (by xgo_midway) (by simp only [readMemory]) (by simp only [readMemory])
      (i := i + 1) (t := t + x.strippedSize) (by omega) (by xgo_word) (by xgo_word) (by xgo_word)
      (by xgo_word) (by simpa only [↓readPut, readKnown] using rows_next rest)
      (fun u g heap done => next u g heap ?_)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- SerializeSizeStripped returns the size of the block without witnesses. -/
theorem leads_blockBaseSize (code : Linked G.p BtcdSizesAMD64.image m) {b : BtcLean.Block}
    (ready : Ready G S r m [] [] (G.deep + 56) 0) (at_ : BlockAt G.base S (r 0) b) :
    Leads G.p G.lib ⟨btcdAMD64BlockBaseSizeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BlockBaseSizeBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 b.strippedSize) := by
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have own := at_.own
  have len := at_.count.len
  have lt := at_.count.small
  simp only [BitVec.add_assoc, addLiterals] at len
  xgo_start 48
  xgo_run 22
  xgo_width 81 2 b.txs.val.length [0, 1, 4, 5, 14, 46, 47, 48] with u one
  xgo_run 149
  refine leads_strippedSizes lt b.txs.val code ready (now.stores (by region)) (by xgo_midway)
    (by simp only [readMemory]) (by simp only [readMemory]) (i := 0)
    (t := width b.txs.val.length + 80) (by omega) (by xgo_word) (by xgo_word) (by xgo_word)
    (by xgo_word) (rows_first at_.txs) fun q g heap done mid now code => ?_
  xgo_resume 48
  xgo_run
  xgo_return
  rw [block_strippedSize]
  xgo_word

set_option maxRecDepth 65536 in
/-- The loop over the transactions adds their full sizes to RDX. -/
theorem leads_fullSizes {post : State → Prop} {r₀ : Nat → Word} {m₀ : Memory} {n : Nat}
    (small : n < 2 ^ 63) (xs : List Tx) (code : Linked G.p BtcdSizesAMD64.image m)
    (ready : Ready G S r₀ m₀ [] [] (G.deep + 24 + 56) 0)
    (now : Now G.base S ⟨r₀ 4, [], 0, m₀⟩ (r₀ 4 + 18446744073709551560#64) (G.deep + 24)
      [(r₀ 4 + 18446744073709551560#64, 56)]
      [(r₀ 4 + 18446744073709551560#64, 56), (r₀ 4, 8)] [] 0 m)
    (mid : Midway G 48 r₀ m₀ r m) {d : Word}
    (slot : readLE m (r₀ 4 + 18446744073709551592#64) 8 = BitVec.ofNat 64 n)
    (slot' : readLE m (r₀ 4 + 18446744073709551600#64) 8 = d)
    {i t : Nat} (count : i + xs.length = n) (len : r 1 = BitVec.ofNat 64 n) (base : r 3 = d)
    (index : r 0 = BitVec.ofNat 64 i) (total : r 2 = BitVec.ofNat 64 t)
    (rows : Pointers G.base S (TxAt G.base S) (d + BitVec.ofNat 64 i <<< 3) xs)
    (next : ∀ q g heap,
      q 2 = BitVec.ofNat 64 (t + (xs.map fun tx => (Codec.encode tx).length).sum) →
      Midway G 48 r₀ m₀ q heap →
      Now G.base S ⟨r₀ 4, [], 0, m₀⟩ (r₀ 4 + 18446744073709551560#64) (G.deep + 24)
        [(r₀ 4 + 18446744073709551560#64, 56)]
        [(r₀ 4 + 18446744073709551560#64, 56), (r₀ 4, 8)] [] 0 heap →
      Linked G.p BtcdSizesAMD64.image heap →
      Leads G.p G.lib ⟨0x75e77a#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x75e775#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f m i t with
  | nil =>
    xgo_resume 48
    xgo_run
    rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by simpa using count.ge))]
    exact next r _ m (by simpa using total) mid now code
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    rw [List.length_cons] at count
    xgo_resume 48
    xgo_run
    rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr (by omega))]
    xgo_run
    xgo_call leads_txSize with q heap size
    xgo_run 149
    refine ih code now (by xgo_midway) (by simp only [readMemory]) (by simp only [readMemory])
      (i := i + 1) (t := t + (Codec.encode x).length) (by omega) (by xgo_word) (by xgo_word)
      (by xgo_word) (by xgo_word) (by simpa only [↓readPut, readKnown] using rows_next rest)
      (fun u g heap done => next u g heap ?_)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- SerializeSize returns the size of the block. -/
theorem leads_blockSize (code : Linked G.p BtcdSizesAMD64.image m) {b : BtcLean.Block}
    (ready : Ready G S r m [] [] (G.deep + 24 + 56) 0) (at_ : BlockAt G.base S (r 0) b) :
    Leads G.p G.lib ⟨btcdAMD64BlockSizeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BlockSizeBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 b.size) := by
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have own := at_.own
  have len := at_.count.len
  have lt := at_.count.small
  simp only [BitVec.add_assoc, addLiterals] at len
  xgo_start 48
  xgo_run 22
  xgo_width 81 2 b.txs.val.length [0, 1, 4, 5, 14, 46, 47, 48] with u one
  xgo_run 149
  refine leads_fullSizes lt b.txs.val code ready (now.stores (by region)) (by xgo_midway)
    (by simp only [readMemory]) (by simp only [readMemory]) (i := 0)
    (t := width b.txs.val.length + 80) (by omega) (by xgo_word) (by xgo_word) (by xgo_word)
    (by xgo_word) (rows_first at_.txs) fun q g heap done mid now code => ?_
  xgo_resume 48
  xgo_run
  xgo_return
  rw [block_size]
  xgo_word

set_option maxRecDepth 65536 in
/-- GetBlockWeight returns the weight of the block. -/
theorem leads_blockWeight (code : Linked G.p BtcdSizesAMD64.image m) {b : BtcLean.Block}
    (ready : Ready G S r m [] [] (G.deep + 120) 0)
    (shown : Shown (reads G.p) 8 (r 0, 8)) (own : Within S.I (r 0, 8))
    (at_ : BlockAt G.base S (S.data (r 0)) b) :
    Leads G.p G.lib ⟨btcdAMD64BlockWeightBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BlockWeightBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 b.weight) := by
  xgo_start 32
  xgo_run
  xgo_call leads_blockBaseSize with q heap base
  xgo_run
  xgo_call leads_blockSize with u heap size
  xgo_run
  xgo_return
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Block.weight]
  omega

end BtcLean.Impl.ISA.X86.Chain
