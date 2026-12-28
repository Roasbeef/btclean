import BtcLean.Impl.ISA.BlockImages.BtcdSizesRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Width

/-!
  # The size of a transaction without witnesses in btcd on RV64

  The function baseSize adds the sizes of the inputs and of the outputs in two
  loops and calls nothing.

  Checked claims:
  * `leads_txBaseSize`: the result is the length of the serialization without
    witnesses.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The loop over the inputs adds their sizes to register 7. -/
theorem leads_inputs {post : Btcd.RiscV.State → Prop} (code : Linked G.p BtcdSizesRV64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput)
    {i t : Nat} (count : i + xs.length = n) (len : r 5 = BitVec.ofNat 64 n)
    (limit : r 6 = 253#64) (index : r 9 = BitVec.ofNat 64 i) (total : r 7 = BitVec.ofNat 64 t)
    (rows : Pointers G S (InputAt G S) (r 11) xs)
    (next : ∀ q, q 7 = BitVec.ofNat 64 (t + (xs.map fun s => inputSize s.input).sum) →
      Keeps [1, 2, 6, 8, 10, 27] q r → Leads G.p G.lib ⟨0x2af642#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2af60c#64, r, m⟩ post := by
  induction xs generalizing r i t with
  | nil =>
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact next r (by simpa using total) (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have script := one.script.1.len
    have short := one.script.1.small
    have shown' := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at script
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run 126
    go_width 102 13 x.input.scriptSig.code.val.length
      [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 27] with q size
    go_run 116
    refine ih (i := i + 1) (t := t + inputSize x.input) (by omega) (by go_word) (by go_word)
      (by go_word) (by go_word [inputSize, textSize])
      (by simpa only [↓readPut, readKnown] using rest)
      fun u done kept => next u ?_ (by rv_keeps)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- The loop over the outputs adds their sizes to register 7. -/
theorem leads_outputs {post : Btcd.RiscV.State → Prop} (code : Linked G.p BtcdSizesRV64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List TxOut)
    {i t : Nat} (count : i + xs.length = n) (len : r 8 = BitVec.ofNat 64 n)
    (limit : r 6 = 253#64) (index : r 9 = BitVec.ofNat 64 i) (total : r 7 = BitVec.ofNat 64 t)
    (rows : Pointers G S (OutputAt G S) (r 5) xs)
    (next : ∀ q, q 7 = BitVec.ofNat 64 (t + (xs.map outputSize).sum) →
      Keeps [1, 2, 27] q r → Leads G.p G.lib ⟨0x2af696#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2af65c#64, r, m⟩ post := by
  induction xs generalizing r i t with
  | nil =>
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact next r (by simpa using total) (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have script := one.script.1.len
    have short := one.script.1.small
    have shown' := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at script
    rw [List.length_cons] at count
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run 210
    go_width 180 10 x.scriptPubKey.code.val.length [1, 2, 5, 6, 7, 8, 9, 11, 27] with q size
    go_run 196
    refine ih (i := i + 1) (t := t + outputSize x) (by omega) (by go_word) (by go_word)
      (by go_word) (by go_word [outputSize, textSize])
      (by simpa only [↓readPut, readKnown] using rest)
      fun u done kept => next u ?_ (by rv_keeps)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- baseSize returns the size without witnesses. -/
theorem leads_txBaseSize (code : Linked G.p BtcdSizesRV64.image m) {tx : Tx}
    (ready : Ready G S r m [] [] G.deep 0) (at_ : TxAt G S (r 10) tx) :
    Leads G.p G.lib ⟨btcdRV64TxBaseSizeBase, r, m⟩
      (Returned G ⟨btcdRV64TxBaseSizeBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 tx.strippedSize) := by
  go_leaf
  obtain ⟨shown, own, version, ins, inputs, outs, outputs, lockTime⟩ := at_
  have insLen := ins.len
  have outsLen := outs.len
  simp only [BitVec.add_assoc, addLiterals] at insLen outsLen
  have lt := ins.small
  have lt' := outs.small
  go_run 8
  go_width 48 7 (slots tx).length [1, 2, 5, 6, 10, 27] with u one
  go_run 50
  go_width 90 9 (tx.body.outputs.val.length) [1, 2, 5, 6, 7, 8, 10, 27] with q two
  go_run 116
  refine leads_inputs code still lt (slots tx) (i := 0)
    (t := width (slots tx).length + (width tx.body.outputs.val.length + 8)) (by omega) (by go_word)
    (by go_word) (by go_word) (by go_word) (by simpa only [↓readPut, readKnown] using inputs)
    fun u done kept => ?_
  go_run 196
  refine leads_outputs code still lt' tx.body.outputs.val (i := 0)
    (t := width (slots tx).length + (width tx.body.outputs.val.length + 8) +
      ((slots tx).map fun s => inputSize s.input).sum) (by omega) (by go_word)
    (by go_word) (by go_word) (by go_word) (by simpa only [↓readPut, readKnown] using outputs)
    fun u done kept => ?_
  go_run
  go_return
  go_word [strippedSize_eq_sum]

end BtcLean.Impl.ISA.RV64.Chain
