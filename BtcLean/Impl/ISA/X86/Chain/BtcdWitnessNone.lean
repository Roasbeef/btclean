import BtcLean.Impl.ISA.BlockImages.BtcdWitnessAMD64
import BtcLean.Impl.ISA.BlockRules.WitnessCheck
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Width
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The search for witness data in btcd's ValidateWitnessCommitment on x86-64

  Without a commitment no transaction may have witness data. The function looks
  at the witness of each input of each transaction.

  Checked claims:
  * `leads_witnessInputs`: the loop over the inputs of one transaction.
  * `leads_witnessNone`: the loop over the transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers InputAt BoxAt count_le count_ne_zero)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop over the inputs of one transaction. The function goes on at
`0x7b55e4` when an input has witness items and otherwise at `0x7b55a5`. -/
theorem leads_witnessInputs {post : State → Prop}
    (code : Linked G.p BtcdWitnessAMD64.image m) (still : Still S.I S.start m)
    {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput) {i : Nat} (count : i + xs.length = n)
    (len : r 2 = BitVec.ofNat 64 n) (index : r 6 = BitVec.ofNat 64 i)
    (rows : Pointers G.base S (InputAt G.base S) (r 8 + BitVec.ofNat 64 i <<< 3) xs)
    (bad : ¬(∀ x ∈ xs, x.witness.val = []) → ∀ q g,
      Keeps [0, 1, 3, 4, 5, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x7b55e4#64, q, g, m, fs⟩ post)
    (good : (∀ x ∈ xs, x.witness.val = []) → ∀ q g,
      Keeps [0, 1, 3, 4, 5, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x7b55a5#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b55c5#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i with
  | nil =>
    xgo_run 1157
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simp) r _ (by x_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have items := one.witness.len
    have few := one.witness.small
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    rw [List.forall_mem_cons] at bad good
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run 1220
    rcases Nat.eq_zero_or_pos x.witness.val.length with zero | pos
    · rw [zero, ite_eq_left rfl]
      have empty : x.witness.val = [] := List.length_eq_zero_iff.mp zero
      xgo_run 1189
      exact ih (i := i + 1) (by omega) (by xgo_word) (by xgo_word)
        (by simpa only [↓readPut, readKnown] using rows_next rest)
        (fun h q g kept => bad (fun all => h all.2) q g (by x_keeps))
        (fun h q g kept => good ⟨empty, h⟩ q g (by x_keeps))
    · rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      xgo_run 1220
      exact bad (fun all => by simp [all.1] at pos) _ _ (by x_keeps)

set_option maxRecDepth 65536 in
/-- The loop over the transactions. The function goes on at `0x7b55e4` when a
transaction has witness data and otherwise at `0x7b55d7`. -/
theorem leads_witnessNone {post : State → Prop}
    (code : Linked G.p BtcdWitnessAMD64.image m) (still : Still S.I S.start m)
    {n : Nat} (small : n < 2 ^ 63) (txs : List Tx) {i : Nat} (count : i + txs.length = n)
    (len : r 3 = BitVec.ofNat 64 n) (index : r 1 = BitVec.ofNat 64 i)
    (rows : Pointers G.base S (BoxAt G.base S) (r 0 + BitVec.ofNat 64 i <<< 3) txs)
    (bad : ¬(∀ tx ∈ txs, tx.isSegWit = false) → ∀ q g, Keeps [4, 5, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x7b55e4#64, q, g, m, fs⟩ post)
    (good : (∀ tx ∈ txs, tx.isSegWit = false) → ∀ q g, Keeps [4, 5, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x7b55d7#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b55a8#64, r, f, m, fs⟩ post := by
  induction txs generalizing r f i with
  | nil =>
    xgo_run 1207
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simp) r _ (by x_keeps)
  | cons tx txs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    have shown_ : Shown (reads G.p) 8 _ := one.msg.shown
    have own_ := one.msg.own
    have ins := one.msg.ins.len
    have few := one.msg.ins.small
    have inputs := one.msg.inputs
    simp only [BitVec.add_assoc, addLiterals] at ins
    rw [List.length_cons] at count
    rw [List.forall_mem_cons] at bad good
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run 1189
    refine leads_witnessInputs code still few (slots tx) (i := 0) (by simp) (by xgo_word)
      (by xgo_word) (rows_first (by simpa only [↓readPut, readKnown] using inputs))
      (fun h q g kept => bad (fun all => h ((plain_iff tx).mp all.1)) q g (by x_keeps))
      fun plain q g kept => ?_
    xgo_run 1160
    exact ih (i := i + 1) (by omega) (by xgo_word) (by xgo_word)
      (by simpa only [↓readPut, readKnown] using rows_next rest)
      (fun h q g kept => bad (fun all => h all.2) q g (by x_keeps))
      (fun h q g kept => good ⟨(plain_iff tx).mpr plain, h⟩ q g (by x_keeps))

end BtcLean.Impl.ISA.X86.Chain
