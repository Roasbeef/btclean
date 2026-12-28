import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextRV64
import BtcLean.Impl.ISA.BlockRules.Sizes
import BtcLean.Impl.ISA.BlockRules.WitnessCheck
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.TxState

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
    refine leads_branch (fun none => ?_) fun some => ?_
    · go_run 718
      have empty : x.witness.val = [] := by
        refine List.length_eq_zero_iff.mp ?_
        have := congrArg BitVec.toNat none
        simp only [BitVec.toNat_ofNat] at this
        omega
      refine ih (k := k + 1) ?_ (by tx_fact) (by omega) (by tx_fact)
        (fun h q top thread => bad (fun all => h all.2) q ?_ ?_)
        fun h q top thread at5 at7 at8 => good ⟨empty, h⟩ q ?_ ?_ ?_ ?_ ?_
      · exact rest
      all_goals first | rfl | assumption
    · refine bad (fun all => some ?_) _ (by tx_fact) (by tx_fact)
      rw [all.1]
      rfl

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
  induction txs generalizing r k with
  | nil =>
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simp) _ rfl rfl
  | cons tx txs ih =>
    obtain ⟨shown, inside, one, rest⟩ := rows
    have shown' := one.shown
    have own' := one.own
    have ins := one.ins.len
    have few := one.ins.small
    have inputs := one.inputs
    simp only [BitVec.add_assoc, addLiterals] at ins
    rw [List.length_cons] at count
    rw [List.forall_mem_cons] at bad good
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run 718
    refine leads_contextInputs code still (xs := slots tx) (k := 0) (n := (slots tx).length) ?_
      (by tx_fact) (by simp) few (by tx_fact)
      (fun h q top thread => bad (fun all => h ((plain_iff tx).mp all.1)) q ?_ ?_)
      fun plain q top thread at5 at7 at8 => ?_
    · exact inputs
    · exact top
    · exact thread
    simp only [↓readPut] at top thread at5 at7 at8
    go_run 686
    refine ih (k := k + 1) ?_ (by tx_fact) (by omega) (by tx_fact)
      (fun h q top thread => bad (fun all => h all.2) q ?_ ?_)
      fun h q top thread => good ⟨(plain_iff tx).mpr plain, h⟩ q ?_ ?_
    · exact rest
    all_goals simp only [↓readPut] at *; simp only [*]

end BtcLean.Impl.ISA.RV64.Chain
