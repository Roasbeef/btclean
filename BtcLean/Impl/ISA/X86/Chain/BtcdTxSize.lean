import BtcLean.Impl.ISA.X86.Chain.BtcdTxBaseSize

/-!
  # The size of a transaction in btcd on x86-64

  SerializeSize calls baseSize, looks for an input with a witness and adds the
  sizes of all witnesses if there is one.

  Checked claims:
  * `leads_txSize`: the result is the length of the serialization.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Given Rows Pointers InputAt OutputAt ItemAt TxAt count_le count_ne_zero)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec CountedList)

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop that looks for an input with a witness. -/
theorem leads_anyWitness {post : State → Prop} (code : Linked G.p BtcdSizesAMD64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput)
    {i : Nat} (count : i + xs.length = n) (len : r 1 = BitVec.ofNat 64 n)
    (index : r 3 = BitVec.ofNat 64 i)
    (rows : Pointers G.base S (InputAt G.base S) (r 2 + BitVec.ofNat 64 i <<< 3) xs)
    (none : (xs.any fun s => !s.witness.val.isEmpty) = false →
      ∀ q g, Keeps [0, 1, 2, 4, 5, 14, 46, 47, 48] q r →
        Leads G.p G.lib ⟨0x77000a#64, q, g, m, fs⟩ post)
    (some : (xs.any fun s => !s.witness.val.isEmpty) = true →
      ∀ q g, Keeps [0, 1, 2, 4, 5, 14, 46, 47, 48] q r →
        Leads G.p G.lib ⟨0x770002#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x76fff1#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i with
  | nil =>
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact none rfl r _ (by x_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have items := one.witness.len
    have short := one.witness.small
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    rcases Nat.eq_zero_or_pos x.witness.val.length with zero | pos
    · rw [zero, ite_eq_left rfl]
      have empty : x.witness.val.isEmpty = true := by simpa using List.length_eq_zero_iff.mp zero
      simp only [List.any_cons, empty, Bool.not_true, Bool.false_or] at none some
      xgo_run 49
      exact ih (i := i + 1) (by omega) (by xgo_word) (by xgo_word)
        (by simpa only [↓readPut, readKnown] using rows_next rest)
        (fun h q g kept => none h q g (by x_keeps)) (fun h q g kept => some h q g (by x_keeps))
    · have full : x.witness.val.isEmpty = false := by
        simpa using List.length_pos_iff.mp pos
      rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      exact some (by simp [full]) _ _ (by x_keeps)

set_option maxRecDepth 65536 in
/-- The loop over the items of a witness adds their sizes to R8. -/
theorem leads_witnessItems {post : State → Prop} (code : Linked G.p BtcdSizesAMD64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List (CountedList UInt8))
    {i t : Nat} (count : i + xs.length = n) (len : r 7 = BitVec.ofNat 64 n)
    (index : r 9 = BitVec.ofNat 64 i) (total : r 8 = BitVec.ofNat 64 t)
    (rows : Rows G.base S 24 (fun a item => ItemAt G.base S a item.val) (r 6) xs)
    (next : ∀ q g, q 8 = BitVec.ofNat 64 (t + (xs.map fun item => textSize item.val).sum) →
      Keeps [0, 1, 2, 3, 4, 5, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x770010#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x770081#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i t with
  | nil =>
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact next r _ (by simpa using total) (by x_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have script := one.1.len
    have short := one.1.small
    rw [List.length_cons] at count
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run 205
    xgo_width 179 11 x.val.length [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 46, 47, 48] with q size
    xgo_run 193
    refine ih (i := i + 1) (t := t + textSize x.val) (by omega) (by xgo_word) (by xgo_word)
      (by xgo_word [textSize]) (by simpa only [↓readPut, readKnown] using rest)
      fun u g done kept => next u g ?_ (by x_keeps)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- The loop over the witnesses adds their sizes to RBX. -/
theorem leads_witnesses {post : State → Prop} (code : Linked G.p BtcdSizesAMD64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput)
    {i t : Nat} (count : i + xs.length = n) (len : r 1 = BitVec.ofNat 64 n)
    (index : r 0 = BitVec.ofNat 64 i) (total : r 3 = BitVec.ofNat 64 t)
    (rows : Pointers G.base S (InputAt G.base S) (r 2 + BitVec.ofNat 64 i <<< 3) xs)
    (next : ∀ q g, q 3 = BitVec.ofNat 64 (t + (xs.map fun s => witnessSize s.witness).sum) →
      Keeps [4, 5, 14, 46, 47, 48] q r → Leads G.p G.lib ⟨0x7700cc#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x770016#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i t with
  | nil =>
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact next r _ (by simpa using total) (by x_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have items := one.witness.len
    have short := one.witness.small
    have stack := one.items
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run 103
    xgo_width 170 8 x.witness.val.length [0, 1, 2, 3, 4, 5, 6, 7, 14, 46, 47, 48] with q size
    xgo_run 193
    refine leads_witnessItems code still short x.witness.val (i := 0)
      (t := width x.witness.val.length) (by omega) (by xgo_word) (by xgo_word)
      (by xgo_word) (by simpa only [↓readPut, readKnown] using stack) fun u g done kept => ?_
    xgo_run 86
    refine ih (i := i + 1) (t := t + witnessSize x.witness) (by omega) (by xgo_word) (by xgo_word)
      (by xgo_word [witnessSize]) (by simpa only [↓readPut, readKnown] using rows_next rest)
      fun u g done kept => next u g ?_ (by x_keeps)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- SerializeSize returns the size of the whole transaction. The caller has a slot
for the argument above the return address. -/
theorem leads_txSize (code : Linked G.p BtcdSizesAMD64.image m) {tx : Tx}
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 24) 0)
    (slot : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (at_ : TxAt G.base S (r 0) tx) :
    Leads G.p G.lib ⟨btcdAMD64TxSizeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TxSizeBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 (Codec.encode tx).length) := by
  have shown : Shown (reads G.p) 8 (r 0, 64) := at_.shown
  have own := at_.own
  have inputs := at_.inputs
  have insLen := at_.ins.len
  simp only [BitVec.add_assoc, addLiterals] at insLen
  have lt := at_.ins.small
  xgo_start 16
  xgo_run
  xgo_call leads_txBaseSize with q heap base
  xgo_run 49
  refine leads_anyWitness code still lt (slots tx) (i := 0) (by omega) (by xgo_word) (by xgo_word)
    (by simpa only [↓readPut, readKnown] using rows_first inputs)
    (fun dry q g kept => ?_) (fun wet q g kept => ?_)
  · xgo_run
    xgo_return
    rw [size_eq_sum, carries, dry, ite_eq_right Bool.false_ne_true, Nat.add_zero]
  · xgo_run 86
    refine leads_witnesses code still lt (slots tx) (i := 0) (t := tx.strippedSize + 2) (by omega)
      (by xgo_word) (by xgo_word) (by xgo_word)
      (by simpa only [↓readPut, readKnown] using rows_first inputs)
      fun u g done kept => ?_
    xgo_run
    xgo_return
    rw [size_eq_sum, carries, wet, ite_eq_left rfl]
    xgo_word

end BtcLean.Impl.ISA.X86.Chain
