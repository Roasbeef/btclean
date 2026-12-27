import BtcLean.Impl.ISA.BlockRules.BodyCheck
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.X86.Chain.BtcdCountTx

/-!
  # The signature operations of a block in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_sanitySigOps`: the function adds the counts of all transactions and
    rejects a block with more than 80000 units.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers BoxAt count_le count_lt)
open BtcLean.Impl.ISA.RV64.Chain (ShortScripts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory} {a fs : Word} {f : Flags}

/-- This pays for the counts of these transactions. -/
def countsCost (G : Program) (txs : List Tx) : Nat := (txs.map (countCost G)).sum

set_option maxRecDepth 65536 in
/-- The loop has the index `i` and has counted `done` signature operations. The
transactions `xs` are left. The function goes on at `0x7c31ed` if there are too
many operations and otherwise at `0x7c3298`. -/
theorem leads_sanitySigOps {post : State → Prop} (rt : Runtime G)
    (lib : TokenLibrary G) (table : OpcodeRecords G S) (room : SanityRoom G c)
    (few : c.txs.length < 2 ^ 62) (xs : List Tx) {i done : Nat}
    (left : i + xs.length = c.txs.length) (st : SanityState G S c more (countsCost G xs + e) r m)
    (slots_ : SanitySlots c a m)
    (items : Pointers G.base S (BoxAt G.base S) (a + BitVec.ofNat 64 i <<< 3) xs)
    (short : ∀ tx ∈ xs, ShortScripts tx ∧ tx.strippedSize < 2 ^ 32)
    (at0 : r 0 = BitVec.ofNat 64 i) (at2 : r 2 = BitVec.ofNat 64 (4 * done))
    (at1 : r 1 = BitVec.ofNat 64 c.txs.length) (small : 4 * done ≤ 80000)
    (bad : 80000 < 4 * (done + (xs.map Tx.legacySigOpCount).sum) → ∀ q g heap,
      SanityState G S c more e q heap → Leads G.p G.lib ⟨0x7c31ed#64, q, g, heap, fs⟩ post)
    (good : 4 * (done + (xs.map Tx.legacySigOpCount).sum) ≤ 80000 → ∀ q g heap,
      SanityState G S c more e q heap → Leads G.p G.lib ⟨0x7c3298#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c31ad#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f m i done with
  | nil =>
    sanity_open room st
    simp only [List.length_nil, Nat.add_zero] at left
    subst left
    xgo_run
    rw [ite_eq_left le_rfl]
    exact good (by simpa using small) _ _ m (by xsanity_state)
  | cons tx xs ih =>
    rw [List.length_cons] at left
    have cost : countsCost G (tx :: xs) = countCost G tx + countsCost G xs := by
      rw [countsCost, List.map_cons, List.sum_cons, countsCost]
    rw [cost, Nat.add_assoc] at st
    obtain ⟨one_slot, two_slot⟩ := slots_
    obtain ⟨shown', inside, box, tail⟩ := rows_cons items
    obtain ⟨scripts, size⟩ := short tx (.head _)
    have limit := sigOps_le_size tx
    have shown0 : Shown (reads G.p) 8 _ := box.shown
    have own0 := box.own
    rw [List.map_cons, List.sum_cons] at bad good
    sanity_open room st
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    xgo_boxes leads_countTx (tx := tx) rt lib table sigOps with q heap count
    · exact box.msg
    xgo_run
    have sum : BitVec.ofNat 64 (4 * done) + BitVec.ofNat 64 tx.legacySigOpCount <<< 2 =
        BitVec.ofNat 64 (4 * (done + tx.legacySigOpCount)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    rw [sum, ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    have most : (BitVec.ofNat 64 (4 * (done + tx.legacySigOpCount))).toInt ≤ 80000 ↔
        4 * (done + tx.legacySigOpCount) ≤ 80000 :=
      count_le (b := 80000) (by omega) (by decide)
    by_cases fits : 4 * (done + tx.legacySigOpCount) ≤ 80000
    · rw [ite_eq_left (most.mpr fits)]
      xgo_run 1869
      refine ih (i := i + 1) (done := done + tx.legacySigOpCount) (by omega) (by xsanity_state)
        ⟨by xtx_fact, by xtx_fact⟩ (rows_next tail) (fun tx mem => short tx (.tail _ mem)) ?_
        (by xtx_fact) (by xtx_fact) fits (fun over => bad (by omega)) (fun all => good (by omega))
      simp only [↓readPut, BitVec.ofNat_add]
    · rw [ite_eq_right (most.not.mpr fits)]
      exact bad (by omega) _ _ _ (by xsanity_state)

end BtcLean.Impl.ISA.X86.Chain
