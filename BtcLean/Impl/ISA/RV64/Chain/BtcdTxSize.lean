import BtcLean.Impl.ISA.RV64.Chain.BtcdTxBaseSize

/-!
  # The size of a transaction in btcd on RV64

  SerializeSize looks for an input with a witness. If there is one, it adds
  the marker, the flag and the sizes of all witnesses to the size without
  witnesses.

  Checked claims:
  * `leads_txSize`: the result is the length of the serialization.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules BtcLean.Serialize

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The loop that looks for an input with a witness. -/
theorem leads_anyWitness {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdSizesRV64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput)
    {i : Nat} (count : i + xs.length = n) (len : r 5 = BitVec.ofNat 64 n)
    (index : r 8 = BitVec.ofNat 64 i) (rows : Pointers G S (InputAt G S) (r 6) xs)
    (none : (xs.any fun s => !s.witness.val.isEmpty) = false →
      ∀ q, Keeps [1, 2, 5, 7, 10, 27] q r → Leads G.p G.lib ⟨0x2af6f8#64, q, m⟩ post)
    (some : (xs.any fun s => !s.witness.val.isEmpty) = true →
      ∀ q, Keeps [1, 2, 5, 7, 10, 27] q r → Leads G.p G.lib ⟨0x2af6ee#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2af6dc#64, r, m⟩ post := by
  induction xs generalizing r i with
  | nil =>
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact none rfl r (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have items := one.witness.len
    have short := one.witness.small
    have shown' := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    rcases Nat.eq_zero_or_pos x.witness.val.length with zero | pos
    · rw [zero, ite_eq_left rfl]
      have empty : x.witness.val.isEmpty = true := by simpa using List.length_eq_zero_iff.mp zero
      simp only [List.any_cons, empty, Bool.not_true, Bool.false_or] at none some
      go_run 60
      exact ih (i := i + 1) (by omega) (by go_word) (by go_word)
        (by simpa only [↓readPut, readKnown] using rest)
        (fun h q kept => none h q (by rv_keeps)) (fun h q kept => some h q (by rv_keeps))
    · have full : x.witness.val.isEmpty = false := by
        simpa using List.length_pos_iff.mp pos
      rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      exact some (by simp [full]) _ (by rv_keeps)

set_option maxRecDepth 65536 in
/-- The loop over the items of a witness adds their sizes to register 12. -/
theorem leads_witnessItems {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdSizesRV64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List (CountedList UInt8))
    {i t : Nat} (count : i + xs.length = n) (len : r 11 = BitVec.ofNat 64 n)
    (limit : r 10 = 253#64) (index : r 13 = BitVec.ofNat 64 i) (total : r 12 = BitVec.ofNat 64 t)
    (rows : Rows G S 24 (fun a item => ItemAt G S a item.val) (r 7) xs)
    (next : ∀ q, q 12 = BitVec.ofNat 64 (t + (xs.map fun item => textSize item.val).sum) →
      Keeps [1, 2, 5, 6, 8, 9, 10, 27] q r → Leads G.p G.lib ⟨0x2af700#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2af758#64, r, m⟩ post := by
  induction xs generalizing r i t with
  | nil =>
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact next r (by simpa using total) (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have script := one.1.len
    have short := one.1.small
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run 194
    go_width 172 15 x.val.length [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 27] with q size
    go_run 184
    refine ih (i := i + 1) (t := t + textSize x.val) (by omega) (by go_word) (by go_word)
      (by go_word) (by go_word [textSize]) (by simpa only [↓readPut, readKnown] using rest)
      fun u done kept => next u ?_ (by rv_keeps)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- The loop over the witnesses adds their sizes to register 8. -/
theorem leads_witnesses {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdSizesRV64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput)
    {i t : Nat} (count : i + xs.length = n) (len : r 5 = BitVec.ofNat 64 n)
    (index : r 6 = BitVec.ofNat 64 i) (total : r 8 = BitVec.ofNat 64 t)
    (rows : Pointers G S (InputAt G S) (r 7) xs)
    (next : ∀ q, q 8 = BitVec.ofNat 64 (t + (xs.map fun s => witnessSize s.witness).sum) →
      Keeps [1, 2, 27] q r → Leads G.p G.lib ⟨0x2af790#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2af708#64, r, m⟩ post := by
  induction xs generalizing r i t with
  | nil =>
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact next r (by simpa using total) (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have items := one.witness.len
    have short := one.witness.small
    have stack := one.items
    have shown' := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run 122
    go_width 162 12 x.witness.val.length [1, 2, 5, 6, 7, 8, 9, 10, 11, 27] with q size
    go_run 184
    refine leads_witnessItems code still short x.witness.val (i := 0)
      (t := width x.witness.val.length) (by omega) (by go_word) (by go_word) (by go_word)
      (by go_word) (by simpa only [↓readPut, readKnown] using stack) fun u done kept => ?_
    go_run 104
    refine ih (i := i + 1) (t := t + witnessSize x.witness) (by omega) (by go_word) (by go_word)
      (by go_word [witnessSize]) (by simpa only [↓readPut, readKnown] using rest)
      fun u done kept => next u ?_ (by rv_keeps)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- SerializeSize returns the size of the whole transaction. The caller has a slot
for the argument above its stack pointer. -/
theorem leads_txSize (code : Linked G.p BtcdSizesRV64.image m) {tx : Tx}
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [] (G.deep + 16) 0)
    (slot : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) (at_ : TxAt G S (r 10) tx) :
    Leads G.p G.lib ⟨btcdRV64TxSizeBase, r, m⟩
      (Returned G ⟨btcdRV64TxSizeBase, r, m⟩ [(r 2 + 8#64, 8)] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 (Codec.encode tx).length) := by
  have shown := at_.shown
  have own := at_.own
  have inputs := at_.inputs
  have insLen := at_.ins.len
  simp only [BitVec.add_assoc, addLiterals] at insLen
  have lt := at_.ins.small
  go_start 16
  go_run
  go_call leads_txBaseSize with q heap base
  go_run 60
  refine leads_anyWitness code still lt (slots tx) (i := 0) (by omega) (by go_word) (by go_word)
    (by simpa only [↓readPut, readKnown] using inputs) (fun dry q kept => ?_) (fun wet q kept => ?_)
  · go_run
    go_return
    rw [size_eq_sum, carries, dry, ite_eq_right Bool.false_ne_true, Nat.add_zero]
  · go_run 104
    refine leads_witnesses code still lt (slots tx) (i := 0) (t := tx.strippedSize + 2) (by omega)
      (by go_word) (by go_word) (by go_word) (by simpa only [↓readPut, readKnown] using inputs)
      fun u done kept => ?_
    go_run
    go_return
    rw [size_eq_sum, carries, wet, ite_eq_left rfl]
    go_word

end BtcLean.Impl.ISA.RV64.Chain
