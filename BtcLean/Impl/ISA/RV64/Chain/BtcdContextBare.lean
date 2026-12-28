import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextRV64
import BtcLean.Impl.ISA.BlockRules.Sizes
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.TxState

-- UNFINISHED: the two proofs end in `sorry`. Not imported. See HANDOFF.md.
/-!
  # The search for witness data in btcd's checkBlockContext on RV64

  Before segwit no transaction may have witness data. The function looks at the witness of
  each input of each transaction of the message.

  Checked claims:
  * `leads_contextInputs`: the loop over the inputs of one transaction.
  * `leads_contextBare`: the loop over the transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The loop over the inputs of one transaction. The function goes on at `0x2fb6c4` when an
input has witness items and otherwise at `0x2fb690`. -/
theorem leads_contextInputs {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdBlockContextRV64.image m) (still : Still S.I S.start m)
    {xs : List SegwitInput} (rows : Pointers G S (InputAt G S) (r 9) xs) {k n : Nat}
    (index : r 11 = BitVec.ofNat 64 k) (count : k + xs.length = n) (small : n < 2 ^ 63)
    (len : r 6 = BitVec.ofNat 64 n)
    (bad : ¬(∀ x ∈ xs, x.witness.val = []) → ∀ q, q 2 = r 2 → q 27 = r 27 →
      Leads G.p G.lib ⟨0x2fb6c4#64, q, m⟩ post)
    (good : (∀ x ∈ xs, x.witness.val = []) → ∀ q, q 2 = r 2 → q 27 = r 27 → q 5 = r 5 →
      q 7 = r 7 → q 8 = r 8 → Leads G.p G.lib ⟨0x2fb690#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2fb6b6#64, r, m⟩ post := by
  induction xs generalizing r k with
  | nil =>
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simp) _ rfl rfl rfl rfl rfl
  | cons x xs ih =>
    obtain ⟨shown, inside, one, rest⟩ := rows
    have shown' := one.shown
    have own := one.own
    have items := one.witness.len
    have few := one.witness.small
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    rw [List.forall_mem_cons] at bad good
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    sorry

set_option maxRecDepth 65536 in
/-- The loop over the transactions. The function goes on at `0x2fb6c4` when a transaction
has witness data and otherwise at `0x2fb65c`. -/
theorem leads_contextBare {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdBlockContextRV64.image m) (still : Still S.I S.start m)
    {txs : List Tx} (rows : Pointers G S (TxAt G S) (r 6) txs) {k n : Nat}
    (index : r 7 = BitVec.ofNat 64 k) (count : k + txs.length = n) (small : n < 2 ^ 63)
    (len : r 5 = BitVec.ofNat 64 n)
    (bad : ¬(∀ tx ∈ txs, tx.isSegWit = false) → ∀ q, q 2 = r 2 → q 27 = r 27 →
      Leads G.p G.lib ⟨0x2fb6c4#64, q, m⟩ post)
    (good : (∀ tx ∈ txs, tx.isSegWit = false) → ∀ q, q 2 = r 2 → q 27 = r 27 →
      Leads G.p G.lib ⟨0x2fb65c#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2fb696#64, r, m⟩ post := by
  sorry

end BtcLean.Impl.ISA.RV64.Chain
