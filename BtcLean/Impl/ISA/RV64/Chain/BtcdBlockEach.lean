import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxSanity

/-!
  # The checks of each transaction in btcd's checkBlockSanity on RV64

  Checked claims:
  * `leads_sanityEach`: the function calls CheckTransactionSanity for each
    transaction. It returns the first error, and otherwise goes on at the merkle
    root.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory} {a : Word}

/-- This pays for the checks of these transactions. -/
def eachCost (G : Program) (V : SetView) (txs : List Tx) : Nat :=
  (txs.map fun tx => 4 * G.fee + V.total (slots tx).length).sum

set_option maxRecDepth 65536 in
/-- The loop has the index `i`, and the transactions `xs` are left. The function
goes on at `0x2fa67c` if one of them fails and otherwise at `0x2fa686`. -/
theorem leads_sanityEach {post : Btcd.RiscV.State → Prop} (rt : Runtime G) (lib : BlockLibrary G)
    (gl : Globals G S) (sets : SetLibrary G V) (room : SanityRoom G c)
    (few : c.txs.length < 2 ^ 62) (xs : List Tx) {i : Nat} (left : i + xs.length = c.txs.length)
    (st : SanityState G S c more (eachCost G V xs + e) r m) (slots_ : SanitySlots c a m)
    (items : Pointers G S (BoxAt G S) (r 10) xs) (short : ∀ tx ∈ xs, tx.strippedSize < 2 ^ 63)
    (at6 : r 6 = BitVec.ofNat 64 i) (at11 : r 11 = BitVec.ofNat 64 c.txs.length)
    (bad : (¬∀ tx ∈ xs, tx.CheckTransaction) → ∀ q heap, SanityState G S c more e q heap →
      q 10 = ruleErrorTable → Leads G.p G.lib ⟨0x2fa67c#64, q, heap⟩ post)
    (good : (∀ tx ∈ xs, tx.CheckTransaction) → ∀ q heap, SanityState G S c more e q heap →
      SanitySlots c a heap → Leads G.p G.lib ⟨0x2fa686#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fa668#64, r, m⟩ post := by
  induction xs generalizing r m i with
  | nil =>
    obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread,
      back, self, msg⟩ := st
    simp only [List.length_nil, Nat.add_zero] at left
    subst left
    go_run
    rw [ite_eq_left le_rfl]
    exact good (by simp) r m (by sanity_state) slots_
  | cons tx xs ih =>
    rw [List.length_cons] at left
    have cost : eachCost G V (tx :: xs) =
        4 * G.fee + V.total (slots tx).length + eachCost G V xs := by
      rw [eachCost, List.map_cons, List.sum_cons, eachCost]
    rw [cost] at st
    obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread,
      back, self, msg⟩ := st
    obtain ⟨one_slot, two_slot⟩ := slots_
    obtain ⟨shown', inside, box, tail⟩ := items
    have frame := room.frame
    have still := now.world.still
    have skirts := now.skirts
    have shown0 := box.shown
    have own0 := box.own
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    go_boxes leads_txSanity (tx := tx) rt gl lib sets with q heap verdict
    · exact box.msg
    · exact short tx (.head _)
    by_cases ok : tx.CheckTransaction
    · have at10 := verdict.1 ok
      go_run 856
      refine ih (i := i + 1) (by omega) (by sanity_state) ⟨by tx_fact, by tx_fact⟩ ?_
        (fun tx mem => short tx (.tail _ mem)) (by tx_fact) (by tx_fact)
        (fun h => bad fun all => h fun tx mem => all tx (.tail _ mem))
        (fun h => good (List.forall_mem_cons.mpr ⟨ok, h⟩))
      simpa only [↓readPut] using tail
    · have at10 := verdict.2 ok
      go_run 876
      exact bad (fun all => ok (all tx (.head _))) _ _ (by sanity_state) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain
