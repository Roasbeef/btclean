import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextAMD64
import BtcLean.Impl.ISA.BlockRules.WitnessCheck
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Width
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The search for witness data in btcd's checkBlockContext on x86-64

  Before segwit no transaction may have witness data. The function looks at the witness of
  each input of each transaction of the message.

  Checked claims:
  * `leads_contextInputs`: the loop over the inputs of one transaction.
  * `leads_contextBare`: the loop over the transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers InputAt TxAt count_le count_ne_zero)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop over the inputs of one transaction. The function goes on at `0x7cbac9` when an
input has witness items and otherwise at `0x7cba9b`. -/
theorem leads_contextInputs {post : State → Prop}
    (code : Linked G.p BtcdBlockContextAMD64.image m) (still : Still S.I S.start m)
    {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput) {i : Nat} (count : i + xs.length = n)
    (len : r 8 = BitVec.ofNat 64 n) (index : r 3 = BitVec.ofNat 64 i)
    (rows : Pointers G.base S (InputAt G.base S) (r 9 + BitVec.ofNat 64 i <<< 3) xs)
    (bad : ¬(∀ x ∈ xs, x.witness.val = []) → ∀ q g, Keeps [1, 2, 4, 5, 6, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x7cbac9#64, q, g, m, fs⟩ post)
    (good : (∀ x ∈ xs, x.witness.val = []) → ∀ q g, Keeps [1, 2, 4, 5, 6, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x7cba9b#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7cbab9#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f i with
  | nil =>
    xgo_run 1017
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
    xgo_run
    rcases Nat.eq_zero_or_pos x.witness.val.length with zero | pos
    · rw [zero, ite_eq_left rfl]
      have empty : x.witness.val = [] := List.length_eq_zero_iff.mp zero
      xgo_run 1017
      exact ih (i := i + 1) (by omega) (by xgo_word) (by xgo_word)
        (by simpa only [↓readPut, readKnown] using rows_next rest)
        (fun h q g kept => bad (fun all => h all.2) q g (by x_keeps))
        (fun h q g kept => good ⟨empty, h⟩ q g (by x_keeps))
    · rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
      exact bad (fun all => by simp [all.1] at pos) _ _ (by x_keeps)

set_option maxRecDepth 65536 in
/-- The loop over the transactions. The function goes on at `0x7cbac9` when a transaction
has witness data and otherwise at `0x7cba54`. -/
theorem leads_contextBare {post : State → Prop}
    (code : Linked G.p BtcdBlockContextAMD64.image m) (still : Still S.I S.start m)
    {n : Nat} (small : n < 2 ^ 63) (txs : List Tx) {i : Nat} (count : i + txs.length = n)
    (len : r 2 = BitVec.ofNat 64 n) (index : r 1 = BitVec.ofNat 64 i)
    (rows : Pointers G.base S (TxAt G.base S) (r 6 + BitVec.ofNat 64 i <<< 3) txs)
    (bad : ¬(∀ tx ∈ txs, tx.isSegWit = false) → ∀ q g, Keeps [4, 5, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x7cbac9#64, q, g, m, fs⟩ post)
    (good : (∀ tx ∈ txs, tx.isSegWit = false) → ∀ q g, Keeps [4, 5, 14, 46, 47, 48] q r →
      Leads G.p G.lib ⟨0x7cba54#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7cbaa0#64, r, f, m, fs⟩ post := by
  induction txs generalizing r f i with
  | nil =>
    xgo_run 992
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simp) r _ (by x_keeps)
  | cons tx txs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows_cons rows
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    have ins := one.ins.len
    have few := one.ins.small
    have inputs := one.inputs
    simp only [BitVec.add_assoc, addLiterals] at ins
    rw [List.length_cons] at count
    rw [List.forall_mem_cons] at bad good
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run 1017
    refine leads_contextInputs code still few (slots tx) (i := 0) (by simp) (by xgo_word)
      (by xgo_word) (rows_first (by simpa only [↓readPut, readKnown] using inputs))
      (fun h q g kept => bad (fun all => h ((plain_iff tx).mp all.1)) q g (by x_keeps))
      fun plain q g kept => ?_
    xgo_run 992
    exact ih (i := i + 1) (by omega) (by xgo_word) (by xgo_word)
      (by simpa only [↓readPut, readKnown] using rows_next rest)
      (fun h q g kept => bad (fun all => h all.2) q g (by x_keeps))
      (fun h q g kept => good ⟨(plain_iff tx).mpr plain, h⟩ q g (by x_keeps))

end BtcLean.Impl.ISA.X86.Chain
