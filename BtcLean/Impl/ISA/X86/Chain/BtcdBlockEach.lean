import BtcLean.Impl.ISA.X86.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.X86.Chain.BtcdTxSanity

/-!
  # The checks of each transaction in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_sanityEach`: the function calls CheckTransactionSanity for each
    transaction. It returns the first error, and otherwise goes on at the merkle
    root.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given SetView Pointers BoxAt count_le)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : SetView} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory} {a fs : Word} {f : Flags}

/-- This pays for the checks of these transactions. -/
def eachCost (G : Program) (V : SetView) (txs : List Tx) : Nat :=
  (txs.map fun tx => 4 * G.fee + V.total (slots tx).length).sum

set_option maxRecDepth 65536 in
/-- The loop has the index `i`, and the transactions `xs` are left. The function
goes on at `0x7ca431` if one of them fails and otherwise at `0x7ca43a`. -/
theorem leads_sanityEach {post : State → Prop} (rt : Runtime G) (lib : BlockLibrary G)
    (gl : Globals G S) (sets : SetLibrary G V) (room : SanityRoom G c)
    (few : c.txs.length < 2 ^ 62) (xs : List Tx) {i : Nat} (left : i + xs.length = c.txs.length)
    (st : SanityState G S c more (eachCost G V xs + e) r m) (slots_ : SanitySlots c a m)
    (items : Pointers G.base S (BoxAt G.base S) (a + BitVec.ofNat 64 i <<< 3) xs)
    (short : ∀ tx ∈ xs, tx.strippedSize < 2 ^ 63) (at0 : r 0 = a)
    (at1 : r 1 = BitVec.ofNat 64 i) (at3 : r 3 = BitVec.ofNat 64 c.txs.length)
    (bad : (¬∀ tx ∈ xs, tx.CheckTransaction) → ∀ q g heap, SanityState G S c more e q heap →
      q 0 = ruleErrorTable → Leads G.p G.lib ⟨0x7ca431#64, q, g, heap, fs⟩ post)
    (good : (∀ tx ∈ xs, tx.CheckTransaction) → ∀ q g heap, SanityState G S c more e q heap →
      SanitySlots c a heap → Leads G.p G.lib ⟨0x7ca43a#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7ca416#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f m i with
  | nil =>
    sanity_open room st
    simp only [List.length_nil, Nat.add_zero] at left
    subst left
    xgo_run
    rw [ite_eq_left le_rfl]
    exact good (by simp) r _ m (by xsanity_state) slots_
  | cons tx xs ih =>
    rw [List.length_cons] at left
    have cost : eachCost G V (tx :: xs) =
        4 * G.fee + V.total (slots tx).length + eachCost G V xs := by
      rw [eachCost, List.map_cons, List.sum_cons, eachCost]
    rw [cost] at st
    obtain ⟨one_slot, two_slot⟩ := slots_
    obtain ⟨shown', inside, box, tail⟩ := rows_cons items
    have shown0 : Shown (reads G.p) 8 _ := box.shown
    have own0 := box.own
    sanity_open room st
    obtain ⟨u, start, writes_, cost_, bs, txs, hs⟩ := c
    dsimp only [SanityCall.A, SanitySlots] at *
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    xgo_boxes leads_txSanity (tx := tx) rt gl lib sets sizes with q heap verdict
    · exact box.msg
    · exact short tx (.head _)
    by_cases ok : tx.CheckTransaction
    · have at0 := verdict.1 ok
      xgo_run 1142
      refine ih (i := i + 1) (by omega) (by xsanity_state) ⟨by xtx_fact, by xtx_fact⟩
        (rows_next tail) (fun tx mem => short tx (.tail _ mem)) (by xtx_fact) ?_ (by xtx_fact)
        (fun h => bad fun all => h fun tx mem => all tx (.tail _ mem))
        (fun h => good (List.forall_mem_cons.mpr ⟨ok, h⟩))
      simp only [↓readPut, BitVec.ofNat_add]
    · have at0 := verdict.2 ok
      xgo_run 1169
      exact bad (fun all => ok (all tx (.head _))) _ _ _ (by xsanity_state) (by xtx_fact)

end BtcLean.Impl.ISA.X86.Chain
