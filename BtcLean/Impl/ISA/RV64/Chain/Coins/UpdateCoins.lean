import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Reserve
import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Round
import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Start

/-!
# `UpdateCoins`

The function moves the coins that a transaction spends from the view to the undo data, and
adds the coins of its outputs. It skips the first part for a coinbase.

Checked claims:

* `updateAll`: the loop over the inputs.
* `leads_updateCoins`: after the machine code of Bitcoin Core v28.0 for RV64 has returned,
  the view stands for the set that `UtxoSet.applyCore` gives, and the undo data holds the
  coins that `Tx.spentCoins?` gives.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r : Nat → Word} {cell b : Word} {tx : Tx} {coins : UtxoSet} {F : List (Word × Nat)}
  {i height : Nat} {m : Memory}

/-- The loop takes the coins of all inputs. -/
theorem updateAll (spend : SpendsCoins V lib m) (site : UpdateSite V r tx coins height F m)
    (start : readLE m (r 10) 8 = b) (plain : ¬tx.Coinbase) {t : State} {k : Nat}
    (rest : i + k = tx.body.inputs.val.length) (lt : i < tx.body.inputs.val.length)
    (now : UpdateLoop V lib cell b r tx coins F m i t) :
    Leads p lib t (UpdateDone V lib cell b r tx coins F m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (updateRound spend site start plain lt now).bind ?_
    rintro t (⟨more, now⟩ | done)
    · exact ih (by omega) more now
    · exact .done done

/-- The transaction has taken the coins of its inputs, and adds the new ones. -/
theorem updateLast (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m)
    (site : UpdateSite V r tx coins height F m) (plain : ¬tx.Coinbase) {t : State}
    (now : UpdateDone V lib cell b r tx coins F m t) :
    Leads p lib t (UpdateBack V r tx coins height F m) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, regs, saved, F', a, cs, size, head, undo, each, now⟩ := now
  dsimp only at at_ regs saved head undo now
  subst at_
  refine updateEnd cover add site saved now (Nat.le_refl _)
    (.inr ⟨plain, a, cs, rfl, size ▸ head, undo, spentCoins_all (by simpa using size)
      fun i lt => ?_⟩) applyCore_plain (fun _ i lt => spendFirst_made (site.fresh plain i lt))
    regs.u2 regs.u8 regs.u20 regs.kept
  rw [each i lt (size ▸ lt), List.getElem_map]

/-- `UpdateCoins` applies a transaction to the set of coins. -/
theorem leads_updateCoins (host : Host p lib cell m) (code : Linked p CoreCoinsRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m) (spend : SpendsCoins V lib m)
    (site : UpdateSite V r tx coins height F m) :
    Leads p lib ⟨coreRV64UpdateCoinsBase, r, m⟩ (UpdateBack V r tx coins height F m) := by
  refine (updateStart host code cover add site).bind ?_
  rintro t (done | ⟨plain, now⟩)
  · exact .done done
  · refine (updateReserve cover site rfl now).bind fun t now => ?_
    exact (updateAll spend site rfl plain (Nat.zero_add _) site.some now).bind fun t now =>
      updateLast cover add site plain now

end BtcLean.Impl.ISA.RV64.Chain
