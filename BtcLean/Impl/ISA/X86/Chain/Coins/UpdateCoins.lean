import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Reserve
import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Round

/-!
# `UpdateCoins` on x86-64

The function moves the coins that a transaction spends from the view to the undo data, and
adds the coins of its outputs. It skips the first part for a coinbase.

Checked claims:

* `updateAll`: the loop over the inputs.
* `updateLast`: after the loop, the function adds the coins of the outputs.
* `leads_updateCoins`: after the machine code of Bitcoin Core v28.0 for x86-64 has returned,
  the view stands for the set that `UtxoSet.applyCore` gives, and the undo data holds the
  coins that `Tx.spentCoins?` gives.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (applyCore_plain spendFirst_made spentCoins_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {f : Flags} {tx : Tx} {coins : UtxoSet} {F : List (Word × Nat)}
  {i height : Nat} {m : Memory} {b : Word}

/-- The loop takes the coins of all inputs. -/
theorem updateAll (host : Host p lib fs) (spend : SpendsCoins V lib fs m)
    (site : UpdateSite V r tx coins height F m) (start : readLE m (r 7) 8 = b)
    (plain : ¬tx.Coinbase) {t : State} {k : Nat} (rest : i + k = tx.body.inputs.val.length)
    (lt : i < tx.body.inputs.val.length) (now : UpdateLoop V fs b r tx coins F m i t) :
    Leads p lib t (UpdateDone V fs b r tx coins F m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (updateRound host spend site start plain lt now).bind ?_
    rintro t (⟨more, now⟩ | done)
    · exact ih (by omega) more now
    · exact .done done

set_option maxRecDepth 65536 in
/-- The transaction has taken the coins of its inputs, and adds the new ones. -/
theorem updateLast (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (add : AddsCoins V lib fs m) (site : UpdateSite V r tx coins height F m)
    (plain : ¬tx.Coinbase) {t : State} (now : UpdateDone V fs b r tx coins F m t) :
    Leads p lib t (UpdateBack V r f fs tx coins height F m) := by
  obtain ⟨pc, u, g, heap, base⟩ := t
  obtain ⟨at_, same, ⟨u4, u5, df⟩, saved, locals, F', a, cs, size, head, undo, each, now⟩ := now
  dsimp only at at_ same u4 u5 df saved locals head undo now
  subst at_ base
  have stack := site.stack
  have view := locals.view
  have object := locals.tx
  have tall := locals.height
  have code' := saved.code .updateCoins
  replace now := fun _ : Unit => now
  x_run code' 614
  refine updateEnd host cover add site saved (now ()) (Nat.le_refl _)
    (.inr ⟨plain, a, cs, rfl, size ▸ head, undo, spentCoins_all (by simpa using size)
      fun i lt => ?_⟩) applyCore_plain (fun _ i lt => spendFirst_made (site.fresh plain i lt))
    (by x_fact) (by x_fact) (by x_fact) ?_ (by x_fact)
  · rw [each i lt (size ▸ lt), List.getElem_map]
  · simp only [↓readPut]
    exact (BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _)

/-- `UpdateCoins` applies a transaction to the set of coins. -/
theorem leads_updateCoins (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (add : AddsCoins V lib fs m)
    (spend : SpendsCoins V lib fs m) (site : UpdateSite V r tx coins height F m) :
    Leads p lib ⟨coreAMD64UpdateCoinsBase, r, f, m, fs⟩
      (UpdateBack V r f fs tx coins height F m) := by
  refine (updateStart host code cover add site).bind ?_
  rintro t (done | ⟨plain, now⟩)
  · exact .done done
  · refine (updateReserve host cover site rfl now).bind fun t now => ?_
    exact (updateAll host spend site rfl plain (Nat.zero_add _) site.some now).bind fun t now =>
      updateLast host cover add site plain now

end BtcLean.Impl.ISA.X86.Chain
