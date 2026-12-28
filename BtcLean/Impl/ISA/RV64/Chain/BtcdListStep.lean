import BtcLean.Impl.ISA.BlockRules.TxBytes
import BtcLean.Impl.ISA.RV64.Chain.BtcdListStore
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxSize
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.RV64.Chain.Go.NewBlockAt
import BtcLean.Impl.ISA.RV64.Chain.Go.NewBoxes
import BtcLean.Impl.ISA.RV64.Chain.MerkleTypes

/-!
  # One pass of the loop in btcd's Block.Transactions on RV64

  Checked claims:
  * `leads_listStep`: one pass makes a btcutil.Tx for one transaction. The structure has
    the transaction and its part of the stored bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S₀ S : Given} {b : BtcLean.Block} {a back base d e sp : Word}
  {j k : Nat} {front rest : List Tx} {tx : Tx} {r : Nat → Word} {m : Memory}
  {post : Btcd.RiscV.State → Prop}

/-- btcd cuts a slice without a branch. This is the offset, because it is less than the
capacity. -/
private theorem mask_back {o cap : Nat} (lt : o < cap) (small : cap < 2 ^ 63) :
    BitVec.ofNat 64 o &&& (BitVec.ofNat 64 o - BitVec.ofNat 64 cap).sshiftRight 63 =
      BitVec.ofNat 64 o := by
  have ones : (BitVec.ofNat 64 o - BitVec.ofNat 64 cap).sshiftRight 63 = BitVec.allOnes 64 := by
    apply BitVec.eq_of_toInt_eq
    have value : (BitVec.ofNat 64 o - BitVec.ofNat 64 cap).toNat = 2 ^ 64 - (cap - o) := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, value, ite_eq_right (by omega),
      Int.shiftRight_eq_div_pow]
    simp only [BitVec.toInt_allOnes]
    omega
  rw [ones, BitVec.and_allOnes]

/-- The serialization of a transaction is not empty. -/
private theorem tx_pos (tx : Tx) : 0 < (Codec.encode tx).length := by
  rw [size_eq_sum, strippedSize_eq_sum]
  omega

set_option maxRecDepth 65536 in
/-- One pass of the loop. -/
theorem leads_listStep (rt : Runtime G) (types : MerkleTypes S₀) (more : Extends S₀ S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (sizes : Linked G.p BtcdSizesRV64.image m)
    (few : b.txs.val.length ≤ 2 ^ 20)
    (shown : Shown G.p.readable 8 (a, 104)) (own₀ : Within S₀.I (a, 32))
    (msg : BlockAt G S₀ (S₀.data a) b)
    (raw : readLE S₀.start (a + 16#64) 8 = 0#64 ∨
      ∃ cap, RawAt G S₀ (a + 8#64) (Codec.encode b) cap)
    (shape : b.txs.val = front ++ tx :: rest) (same : j = rest.length)
    (now : Now G S ⟨base, [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))],
        k + G.fee, m⟩ sp (G.deep + 16)
      [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))]
      [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))] [] (k + G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 88))
    (spill : Owned G.p.readable G.p.writable 8 (sp + 96#64, 8))
    (cells : Owned G.p.readable G.p.writable 8 (a + 72#64, 32))
    (array : Owned G.p.readable G.p.writable 8 (e, 8 * (j + 1)))
    (apart : Apart (sp, 88) (a + 72#64, 32)) (_ : Apart (sp + 96#64, 8) (a + 72#64, 32))
    (far : Away (e, 8 * (j + 1)) [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32)])
    (top : r 2 = sp) (thread : r 27 = G.thread) (at10 : r 10 = a) (at6 : r 6 = e)
    (at7 : r 7 = BitVec.ofNat 64 b.txs.val.length) (at8 : r 8 = BitVec.ofNat 64 front.length)
    (place : readLE S₀.start (a + 16#64) 8 ≠ 0#64 →
      r 5 = BitVec.ofNat 64 (txPlace b.txs.val.length front))
    (link : readLE m sp 8 = back) (self : readLE m (sp + 96#64) 8 = a)
    (num : readLE m (sp + 56#64) 8 = BitVec.ofNat 64 b.txs.val.length)
    (ptr : readLE m (a + 72#64) 8 = d)
    (len : readLE m (a + 80#64) 8 = BitVec.ofNat 64 b.txs.val.length)
    (cap : readLE m (a + 88#64) 8 = BitVec.ofNat 64 b.txs.val.length)
    (zeros : ∀ i < j + 1, readLE m (e + BitVec.ofNat 64 (8 * i)) 8 = 0#64)
    (slot : d + BitVec.ofNat 64 front.length <<< 3 = e)
    (next : ∀ q heap c, Owned G.p.readable G.p.writable 8 (c, 64) →
      Away (c, 64) [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))] →
      NewBox G S₀ heap c tx → readLE heap e 8 = c →
      q 2 = sp → q 27 = G.thread → q 10 = a →
      q 6 = e + 8#64 → q 7 = BitVec.ofNat 64 b.txs.val.length →
      q 8 = BitVec.ofNat 64 (front.length + 1) →
      (readLE S₀.start (a + 16#64) 8 ≠ 0#64 →
        q 5 = BitVec.ofNat 64 (txPlace b.txs.val.length (front ++ [tx]))) →
      Now G S ⟨base, [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))],
          k + G.fee, m⟩ sp (G.deep + 16)
        [(c, 64), (sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))]
        [(c, 64), (sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))] [(c, 64)] k heap →
      readLE heap sp 8 = back → readLE heap (sp + 96#64) 8 = a →
      readLE heap (sp + 56#64) 8 = BitVec.ofNat 64 b.txs.val.length →
      readLE heap (a + 72#64) 8 = d →
      readLE heap (a + 80#64) 8 = BitVec.ofNat 64 b.txs.val.length →
      readLE heap (a + 88#64) 8 = BitVec.ofNat 64 b.txs.val.length →
      (∀ i < j, readLE heap (e + BitVec.ofNat 64 (8 * (i + 1))) 8 = 0#64) →
      Linked G.p BtcdJumpsRV64.image heap → Linked G.p BtcdMerkleRV64.image heap →
      Linked G.p BtcdSizesRV64.image heap →
      Leads G.p G.lib ⟨0x2b9918#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2b9918#64, r, m⟩ post := by
  have flag := rt.flag
  have own := more.within own₀
  have block := more.block msg
  rw [← more.data (own₀.part (by region))] at block
  have total := block.count.small
  have length : b.txs.val.length = front.length + (j + 1) := by
    rw [shape, same, List.length_append, List.length_cons]
  have skirts := now.skirts
  have still := now.world.still
  have shown' := block.shown
  have own' := block.own
  have count := block.count.len
  simp only [BitVec.add_assoc, addLiterals] at count
  obtain ⟨rowShown, rowOwn, _⟩ := block.txs.at_ (i := front.length) (by omega)
  obtain ⟨_, rowOwn₀, item⟩ := msg.txs.at_ (i := front.length) (by omega)
  have list₀ : Within S₀.I (S₀.data a + 104#64, 8) := msg.own.part (by region)
  rw [List.getElem_of_eq shape, List.getElem_append_right le_rfl] at item
  simp only [Nat.sub_self, List.getElem_cons_zero] at item
  obtain ⟨t, at_t⟩ : ∃ t, S.data (S.data (S.data a + 104#64) +
    BitVec.ofNat 64 (8 * front.length)) = t := ⟨_, rfl⟩
  have same_ : S₀.data (S₀.data (S₀.data a + 104#64) +
      BitVec.ofNat 64 (8 * front.length)) = t := by
    rw [← at_t, more.data (own₀.part (by region) : Within S₀.I (a, 8)), more.data list₀,
      more.data rowOwn₀]
  rw [same_] at item
  have item' := more.tx item
  unfold Given.data at at_t
  have first := zeros 0 (by omega)
  rw [Nat.mul_zero, BitVec.add_zero] at first
  have three : BitVec.ofNat 64 front.length <<< 3 = BitVec.ofNat 64 (8 * front.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [← three] at at_t rowShown rowOwn
  go_run
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  go_call rt.newObject _ _ _ 64 8 with q heap ⟨fresh, box, zeros'⟩
  · exact (more.constant types.txBox).own
  · exact (more.constant types.txBox).read 0 8 64 (by decide)
  go_run
  rw [Nat.add_sub_cancel] at now
  go_meet 0x2b9c0c [5 ↦ t, 10] with v heap
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  go_call leads_txSize with v heap size
  go_run
  have at16 : readLE S.start (a + 16#64) 8 = readLE S₀.start (a + 16#64) 8 :=
    more.read (own₀.part (by region))
  have at8' : readLE S.start (a + 8#64) 8 = readLE S₀.start (a + 8#64) 8 :=
    more.read (own₀.part (by region))
  have at24 : readLE S.start (a + 24#64) 8 = readLE S₀.start (a + 24#64) 8 :=
    more.read (own₀.part (by region))
  rcases raw with none | ⟨cap, raw⟩
  · rw [ite_eq_left (at16.trans none)]
    go_run 442
    refine leads_listStore rt jumps code sizes now frame cells array far (i := front.length)
      (by omega) few (by go_word) (by go_word) (by go_word) (by go_word) (by simp only [readMemory])
      (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory])
      (by simp only [readMemory]) (by simp only [readMemory]) slot ?_
    intro w after top thread at10 at6 at7 at8 _ now slot spares jumps code sizes
    have one : NewBox G S₀ after (q 10) tx := {
      msg := by
        simp only [readMemory]
        exact item
      id := by simp only [readMemory]
      wid := by simp only [readMemory]
      flag := by simp only [readMemory]
      raw := .inl ⟨by simp only [readMemory], by simp only [readMemory]⟩ }
    exact next w after (q 10) box (by assumption) one slot top thread at10 at6 at7 at8
      (fun other => absurd none other) (by simpa only [Nat.sub_zero] using now)
      (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory])
      (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory])
      (fun i lt => by
        have old := zeros (i + 1) (by omega)
        simp only [readMemory]) jumps code sizes
  · have bytes := raw.len
    have fit := raw.fit
    have small := raw.small
    have space := raw.space
    simp only [BitVec.add_assoc, addLiterals] at bytes space
    obtain ⟨before, behind, cut, place'⟩ := block_cut shape
    have parts := congrArg List.length cut
    rw [List.length_append, List.length_append, place'] at parts
    have least : 80 ≤ txPlace b.txs.val.length front := by unfold txPlace; omega
    have some_ : readLE S₀.start (a + 16#64) 8 ≠ 0#64 := by
      rw [bytes]
      exact count_ne_zero (by omega) (by omega)
    have at_place := place some_
    have least' := tx_pos tx
    rw [txPlace_append] at next
    generalize txPlace b.txs.val.length front = o at *
    generalize many : (Codec.encode tx).length = size' at *
    rw [at16, ite_eq_right some_]
    go_run
    rw [← BitVec.ofNat_add, ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run
    rw [mask_back (by omega) small]
    go_meet 0x2b9c8e [5, 7, 8, 13] with w heap
    go_run 442
    have text : Text G S₀ (BitVec.ofNat 64 o + readLE S₀.start (a + 8#64) 8)
        (Codec.encode tx) := by
      have := raw.text
      rw [cut] at this
      have := this.right.left
      rwa [place', BitVec.add_comm] at this
    have some' : BitVec.ofNat 64 o + readLE S₀.start (a + 8#64) 8 ≠ 0#64 := by
      intro zero
      have := raw.some
      have whole := raw.text.shown.read.1
      dsimp only at whole
      rw [parts] at whole
      have value := congrArg BitVec.toNat zero
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at value
      have : (readLE S₀.start (a + 8#64) 8).toNat ≠ 0 := fun h =>
        this (BitVec.eq_of_toNat_eq h)
      simp only [BitVec.toNat_ofNat] at value
      omega
    generalize BitVec.ofNat 64 o + readLE S₀.start (a + 8#64) 8 = z at *
    have stored := now.stores (m' := storeLE 8 heap (q 10 + 40#64) z) (by region)
    refine leads_listStore (c := q 10) rt jumps code sizes stored frame cells array far
      (i := front.length) (by omega) few (by go_word) (by go_word) (by go_word) (by go_word)
      (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory])
      (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory]) slot ?_
    intro w after top thread at10 at6 at7 at8 at5 now slot spares jumps code sizes
    have one : NewBox G S₀ after (q 10) tx := {
      msg := by
        simp only [readMemory]
        exact item
      id := by simp only [readMemory]
      wid := by simp only [readMemory]
      flag := by simp only [readMemory]
      raw := by
        refine .inr ⟨cap - o, ?_, ?_, ?_, ?_, by omega, by omega⟩
        · simp only [readMemory]
          exact text
        · simp only [readMemory]
          exact some'
        · simp only [readMemory, many]
        · simp only [readMemory]
          exact gap_ge (by omega) }
    exact next w after (q 10) box (by assumption) one slot top thread at10 at6 at7 at8
      (fun _ => at5.trans (by go_word)) (by simpa only [Nat.sub_zero] using now)
      (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory])
      (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory])
      (fun i lt => by
        have old := zeros (i + 1) (by omega)
        simp only [readMemory]) jumps code sizes

end BtcLean.Impl.ISA.RV64.Chain
