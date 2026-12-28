import BtcLean.Impl.ISA.BlockImages.BtcdSizesAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed
import BtcLean.Impl.ISA.X86.Chain.Go.Width

/-!
  # The size of a transaction without witnesses in btcd on x86-64

  The function baseSize adds the sizes of the inputs and of the outputs in two
  loops and calls nothing.

  Checked claims:
  * `leads_txBaseSize`: the result is the length of the serialization without
    witnesses.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers InputAt OutputAt TxAt count_le)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop over the inputs adds their sizes to RDX. -/
theorem leads_inputs {post : State → Prop} (code : Linked G.p BtcdSizesAMD64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput)
    {i t : Nat} (count : i + xs.length = n) (len : r 1 = BitVec.ofNat 64 n)
    (index : r 6 = BitVec.ofNat 64 i) (total : r 2 = BitVec.ofNat 64 t)
    (rows : Pointers G.base S (InputAt G.base S) (r 7 + BitVec.ofNat 64 i <<< 3) xs)
    (next : ∀ q g, q 2 = BitVec.ofNat 64 (t + (xs.map fun s => inputSize s.input).sum) →
      Keeps [0, 3, 4, 5, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x76ff42#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x76fef6#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i t with
  | nil =>
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact next r _ (by simpa using total) (by x_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have script := one.script.1.len
    have short := one.script.1.small
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at script
    rw [List.length_cons] at count
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run 163
    xgo_width 136 9 x.input.scriptSig.code.val.length
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 46, 47, 48] with q size
    xgo_run 150
    refine ih (i := i + 1) (t := t + inputSize x.input) (by omega) (by xgo_word) (by xgo_word)
      (by xgo_word [inputSize, textSize])
      (by simpa only [↓readPut, readKnown] using rows_next rest)
      fun u g done kept => next u g ?_ (by x_keeps)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- The loop over the outputs adds their sizes to RDX. -/
theorem leads_outputs {post : State → Prop} (code : Linked G.p BtcdSizesAMD64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List TxOut)
    {i t : Nat} (count : i + xs.length = n) (len : r 3 = BitVec.ofNat 64 n)
    (index : r 0 = BitVec.ofNat 64 i) (total : r 2 = BitVec.ofNat 64 t)
    (rows : Pointers G.base S (OutputAt G.base S) (r 1 + BitVec.ofNat 64 i <<< 3) xs)
    (next : ∀ q g, q 2 = BitVec.ofNat 64 (t + (xs.map outputSize).sum) →
      Keeps [4, 5, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x76ff9d#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x76ff58#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i t with
  | nil =>
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact next r _ (by simpa using total) (by x_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have script := one.script.1.len
    have short := one.script.1.small
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at script
    rw [List.length_cons] at count
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run 261
    xgo_width 234 7 x.scriptPubKey.code.val.length [0, 1, 2, 3, 4, 5, 6, 14, 46, 47, 48] with q size
    xgo_run 248
    refine ih (i := i + 1) (t := t + outputSize x) (by omega) (by xgo_word) (by xgo_word)
      (by xgo_word [outputSize, textSize])
      (by simpa only [↓readPut, readKnown] using rows_next rest)
      fun u g done kept => next u g ?_ (by x_keeps)
    rw [done, List.map_cons, List.sum_cons, Nat.add_assoc]

set_option maxRecDepth 65536 in
/-- baseSize returns the size without witnesses. -/
theorem leads_txBaseSize (code : Linked G.p BtcdSizesAMD64.image m) {tx : Tx}
    (ready : Ready G S r m [] [] G.deep 0) (at_ : TxAt G.base S (r 0) tx) :
    Leads G.p G.lib ⟨btcdAMD64TxBaseSizeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TxBaseSizeBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 tx.strippedSize) := by
  xgo_leaf
  obtain ⟨shown, own, version, ins, inputs, outs, outputs, lockTime⟩ := at_
  replace shown : Shown (reads G.p) 8 (r 0, 64) := shown
  have insLen := ins.len
  have outsLen := outs.len
  simp only [BitVec.add_assoc, addLiterals] at insLen outsLen
  have lt := ins.small
  have lt' := outs.small
  xgo_run 4
  xgo_width 58 2 (slots tx).length [0, 1, 4, 5, 14, 46, 47, 48] with u one
  xgo_run 64
  xgo_width 120 6 (tx.body.outputs.val.length) [0, 1, 2, 3, 4, 5, 14, 46, 47, 48] with q two
  xgo_run 150
  refine leads_inputs code still lt (slots tx) (i := 0)
    (t := width (slots tx).length + (width tx.body.outputs.val.length + 8)) (by omega) (by xgo_word)
    (by xgo_word) (by xgo_word) (by simpa only [↓readPut, readKnown] using rows_first inputs)
    fun u g done kept => ?_
  xgo_run 248
  refine leads_outputs code still lt' tx.body.outputs.val (i := 0)
    (t := width (slots tx).length + (width tx.body.outputs.val.length + 8) +
      ((slots tx).map fun s => inputSize s.input).sum) (by omega) (by xgo_word)
    (by xgo_word) (by xgo_word) (by simpa only [↓readPut, readKnown] using rows_first outputs)
    fun u g done kept => ?_
  xgo_run
  xgo_return
  xgo_word [strippedSize_eq_sum]

end BtcLean.Impl.ISA.X86.Chain
