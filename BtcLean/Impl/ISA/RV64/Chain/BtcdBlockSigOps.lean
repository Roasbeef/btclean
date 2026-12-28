import BtcLean.Impl.ISA.BlockRules.BodyCheck
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.RV64.Chain.BtcdCountTx

/-!
  # The signature operations in btcd's checkBlockSanity on RV64

  The last loop of the function adds four times the number of signature
  operations of each transaction. It stops when the sum is above 80,000.

  Checked claims:
  * `leads_sanitySigOps`: the function accepts exactly if the whole sum is at
    most 80,000.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory}

/-- This pays for the counts of these transactions. -/
def countsCost (G : Program) (txs : List Tx) : Nat := (txs.map (countCost G)).sum

set_option maxRecDepth 65536 in
/-- The loop has the index `i` and has counted `done` signature operations. The
transactions `xs` are left. The function goes on at `0x2fa8e6` if there are too
many operations and otherwise at `0x304d90`. -/
theorem leads_sanitySigOps {post : Btcd.RiscV.State → Prop} (rt : Runtime G)
    (lib : TokenLibrary G) (table : OpcodeRecords G S) (room : SanityRoom G c)
    (few : c.txs.length < 2 ^ 62) (xs : List Tx) {i done : Nat}
    (left : i + xs.length = c.txs.length) (st : SanityState G S c more (countsCost G xs + e) r m)
    (slot : readLE m (c.sp + 104#64) 8 = BitVec.ofNat 64 c.txs.length)
    (items : Pointers G S (BoxAt G S) (r 6) xs)
    (short : ∀ tx ∈ xs, ShortScripts tx ∧ tx.strippedSize < 2 ^ 32)
    (at5 : r 5 = BitVec.ofNat 64 i) (at7 : r 7 = BitVec.ofNat 64 (4 * done))
    (at8 : r 8 = BitVec.ofNat 64 c.txs.length) (small : 4 * done ≤ 80000)
    (bad : 80000 < 4 * (done + (xs.map Tx.legacySigOpCount).sum) → ∀ q heap,
      SanityState G S c more e q heap → Leads G.p G.lib ⟨0x2fa8e6#64, q, heap⟩ post)
    (good : 4 * (done + (xs.map Tx.legacySigOpCount).sum) ≤ 80000 → ∀ q heap,
      SanityState G S c more e q heap → Leads G.p G.lib ⟨0x304d90#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fa8ba#64, r, m⟩ post := by
  induction xs generalizing r m i done with
  | nil =>
    obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread,
      back, self, msg⟩ := st
    simp only [List.length_nil, Nat.add_zero] at left
    subst left
    go_run
    rw [ite_eq_left le_rfl]
    exact good (by simpa using small) _ m (by sanity_state)
  | cons tx xs ih =>
    rw [List.length_cons] at left
    have cost : countsCost G (tx :: xs) = countCost G tx + countsCost G xs := by
      rw [countsCost, List.map_cons, List.sum_cons, countsCost]
    rw [cost] at st
    obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread,
      back, self, msg⟩ := st
    obtain ⟨shown', inside, box, tail⟩ := items
    obtain ⟨scripts, size⟩ := short tx (.head _)
    have limit := sigOps_le_size tx
    have frame := room.frame
    have still := now.world.still
    have skirts := now.skirts
    have shown0 := box.shown
    have own0 := box.own
    rw [List.map_cons, List.sum_cons] at bad good
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    go_boxes leads_countTx (tx := tx) rt lib table with q heap count
    · exact box.msg
    go_run
    have sum : BitVec.ofNat 64 tx.legacySigOpCount <<< 2 + BitVec.ofNat 64 (4 * done) =
        BitVec.ofNat 64 (4 * (done + tx.legacySigOpCount)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    rw [sum, ite_eq_right ((count_lt (by omega) (by omega)).not.mpr (by omega))]
    go_run
    have most : (BitVec.ofNat 64 (4 * (done + tx.legacySigOpCount))).toInt ≤ 80000 ↔
        4 * (done + tx.legacySigOpCount) ≤ 80000 :=
      count_le (b := 80000) (by omega) (by decide)
    by_cases fits : 4 * (done + tx.legacySigOpCount) ≤ 80000
    · rw [ite_eq_left (most.mpr fits)]
      go_run 1450
      refine ih (i := i + 1) (done := done + tx.legacySigOpCount) (by omega) (by sanity_state)
        (by tx_fact) ?_ (fun tx mem => short tx (.tail _ mem)) (by tx_fact) (by tx_fact)
        (by tx_fact) fits (fun over => bad (by omega)) (fun all => good (by omega))
      simpa only [↓readPut] using tail
    · rw [ite_eq_right (most.not.mpr fits)]
      exact bad (by omega) _ _ (by sanity_state)

end BtcLean.Impl.ISA.RV64.Chain
