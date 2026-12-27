import BtcLean.Impl.ISA.BlockRules.TxBytes
import BtcLean.Impl.ISA.RV64.Chain.Go.NewBoxes
import BtcLean.Impl.ISA.X86.Chain.BtcdListSlice
import BtcLean.Impl.ISA.X86.Chain.BtcdTxSize
import BtcLean.Impl.ISA.X86.Chain.Go.ListedBlock
import BtcLean.Impl.ISA.X86.Chain.Go.NewBlockAt
import BtcLean.Impl.ISA.X86.Chain.MerkleTypes

/-!
  # One pass of the loop in btcd's Block.Transactions on x86-64

  Checked claims:
  * `leads_listStep`: one pass makes a btcutil.Tx for one transaction. The structure has
    the transaction and its part of the stored bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Extends NewBox RawAt Text count_ne_zero)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S₀ S : Given} {b : BtcLean.Block} {a d e : Word}
  {j k : Nat} {front rest : List Tx} {tx : Tx} {u r : Nat → Word} {start m : Memory}
  {f : Flags} {fs : Word} {post : State → Prop}

/-- The serialization of a transaction is not empty. -/
private theorem tx_pos (tx : Tx) : 0 < (Codec.encode tx).length := by
  rw [size_eq_sum, strippedSize_eq_sum]
  omega

set_option maxRecDepth 65536 in
/-- One pass of the loop. -/
theorem leads_listStep (rt : Runtime G) (types : MerkleTypes S₀) (more : Extends S₀ S)
    (room : ListRoom G u start a) (few : b.txs.val.length ≤ 2 ^ 20)
    (shown : Shown (reads G.p) 8 (a, 104)) (own₀ : Within S₀.I (a, 32))
    (msg : BlockAt G S₀ (S₀.data a) b)
    (raw : readLE S₀.start (a + 16#64) 8 = 0#64 ∨
      ∃ cap, RawAt G.base S₀ (a + 8#64) (Codec.encode b) cap)
    (shape : b.txs.val = front ++ tx :: rest) (same : j = rest.length)
    (now : Now G.base S ⟨u 4, listCells u a e (j + 1), k + G.fee, m⟩
      (u 4 + 18446744073709551528#64) (G.deep + 24) (listCells u a e (j + 1))
      (listCells u a e (j + 1) ++ [(u 4, 8)]) [] (k + G.fee) m)
    (code : ListCode G m) (mid : Midway G 80 u start r m)
    (slots : ListSlots u a d b.txs.val.length m)
    (regs : ListRegisters a d b.txs.val.length front.length r)
    (array : Owned (reads G.p) (writes G.p) 8 (e, 8 * (j + 1)))
    (far : Away (e, 8 * (j + 1)) [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 8),
      (a + 72#64, 32), (u 4, 8)])
    (place : readLE S₀.start (a + 16#64) 8 ≠ 0#64 →
      r 2 = BitVec.ofNat 64 (txPlace b.txs.val.length front))
    (zeros : ∀ i < j + 1, readLE m (e + BitVec.ofNat 64 (8 * i)) 8 = 0#64)
    (slot : d + BitVec.ofNat 64 front.length <<< 3 = e)
    (next : ∀ q g heap c, Owned (reads G.p) (writes G.p) 8 (c, 64) →
      Away (c, 64) (listCells u a e (j + 1) ++ [(u 4, 8)]) →
      NewBox G.base S₀ heap c tx → readLE heap e 8 = c → Midway G 80 u start q heap →
      ListRegisters a d b.txs.val.length (front.length + 1) q →
      (readLE S₀.start (a + 16#64) 8 ≠ 0#64 →
        q 2 = BitVec.ofNat 64 (txPlace b.txs.val.length (front ++ [tx]))) →
      ListSlots u a d b.txs.val.length heap → ListCode G heap →
      Now G.base S ⟨u 4, listCells u a e (j + 1), k + G.fee, m⟩
        (u 4 + 18446744073709551528#64) (G.deep + 24) ((c, 64) :: listCells u a e (j + 1))
        ((c, 64) :: (listCells u a e (j + 1) ++ [(u 4, 8)])) [(c, 64)] k heap →
      (∀ i < j, readLE heap (e + BitVec.ofNat 64 (8 * (i + 1))) 8 = 0#64) →
      Leads G.p G.lib ⟨0x778fea#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x778fea#64, r, f, m, fs⟩ post := by
  have flag := rt.flag
  have own := more.within own₀
  have block := extends_block more msg
  rw [← more.data (own₀.part (by region))] at block
  have total := block.count.small
  have length : b.txs.val.length = front.length + (j + 1) := by
    rw [shape, same, List.length_append, List.length_cons]
  have shown' : Shown (reads G.p) 8 (S.data a, 128) := block.shown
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
  rw [← item_shift] at at_t rowShown rowOwn
  replace rowShown : Shown (reads G.p) 8 (_, 8) := rowShown
  subst slot
  simp only [listCells, List.cons_append, List.nil_append] at now next ⊢
  have ⟨at0, at1, at6, at7⟩ := regs
  list_open room mid slots code
  have low : ¬(BitVec.ofNat 64 b.txs.val.length).toInt ≤ (BitVec.ofNat 64 front.length).toInt := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    omega
  xgo_run
  rw [ite_eq_right low]
  xgo_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 64 8 with q heap ⟨fresh, box, zeros'⟩
  · exact (more.constant types.txBox).own
  · exact (more.constant types.txBox).read 0 8 64 (by decide)
  rename_i clear
  xgo_run
  rw [Nat.add_sub_cancel] at now
  xgo_meet 0x77904d [0, 1 ↦ t] with v heap
  xgo_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  xgo_run
  xgo_call leads_txSize with v heap size
  rw [Nat.sub_zero] at now
  xgo_run
  have at16 : readLE S.start (a + 16#64) 8 = readLE S₀.start (a + 16#64) 8 :=
    more.read (own₀.part (by region))
  have at8' : readLE S.start (a + 8#64) 8 = readLE S₀.start (a + 8#64) 8 :=
    more.read (own₀.part (by region))
  have at24 : readLE S.start (a + 24#64) 8 = readLE S₀.start (a + 24#64) 8 :=
    more.read (own₀.part (by region))
  rcases raw with none | ⟨cap', raw⟩
  · rw [ite_eq_left (at16.trans none)]
    xgo_run 514
    refine leads_listStore rt room now ⟨merkle, sizes⟩ (by xgo_midway)
      ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩ array far
      (i := front.length) (by omega) few (by xtx_fact) (by xtx_fact) (by xtx_fact) rfl ?_
    intro w g after mid regs at2 slots code now slot spares
    simp only [listCells, List.cons_append, List.nil_append] at now spares
    have one : NewBox G.base S₀ after (q 0) tx := {
      msg := by
        simp only [readMemory]
        exact item
      id := by simp only [readMemory]
      wid := by simp only [readMemory]
      flag := by simp only [readMemory]
      raw := .inl ⟨by simp only [readMemory], by simp only [readMemory]⟩ }
    exact next w g after (q 0) box clear one slot mid regs
      (fun other => absurd none other) slots code now
      (fun i lt => by
        have old := zeros (i + 1) (by omega)
        simp only [readMemory])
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
    have text : Text G.base S₀ (BitVec.ofNat 64 o + readLE S₀.start (a + 8#64) 8)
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
    refine leads_listSlice (c := q 0) (size := size') (o := o) (total := cap') rt room now
      ⟨merkle, sizes⟩ (by xgo_midway)
      ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩ shown own box
      clear array far (i := front.length) (by omega) few (by xtx_fact) (by xtx_fact)
      (by xtx_fact) (by simp only [readMemory]; exact at_place) (by xtx_fact) (at24.trans space)
      (by omega) (by omega) small rfl ?_
    intro y g after mid regs at2 slots code now w40 w48 w56 slot spares
    rw [at8'] at w40
    simp only [listCells, List.cons_append, List.nil_append] at now spares
    have one : NewBox G.base S₀ after (q 0) tx := {
      msg := by
        simp only [readMemory]
        exact item
      id := by simp only [readMemory]
      wid := by simp only [readMemory]
      flag := by simp only [readMemory]
      raw := by
        refine .inr ⟨cap' - o, ?_, ?_, ?_, ?_, by omega, by omega⟩
        · rwa [w40]
        · rwa [w40]
        · rw [w48, many]
        · exact w56 }
    exact next y g after (q 0) box clear one slot mid regs
      (fun _ => at2) slots code now
      (fun i lt => by
        have old := zeros (i + 1) (by omega)
        simp only [readMemory])

end BtcLean.Impl.ISA.X86.Chain
