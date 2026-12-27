import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Call
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Point
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Script
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Size

/-!
# `AddCoins`

The function goes over the outputs of a transaction. For each output it builds an outpoint
and a coin in its frame and calls `CCoinsViewCache::AddCoin`.

Checked claims:

* `putRound`: one round of the loop.
* `leads_addCoins`: the machine code of Bitcoin Core v28.0 for RV64 adds the coins of all
  outputs. The view then stands for the set that the second half of `UtxoSet.applyCore`
  gives.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r : Nat → Word} {cell : Word} {tx : Tx} {coins : UtxoSet} {F : List (Word × Nat)}
  {i height : Nat} {m : Memory}

/-- One round of the loop. -/
theorem putRound (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m)
    (site : PutSite V r tx coins height F m) (lt : i < tx.body.outputs.val.length) {t : State}
    (now : PutLoop V lib cell r tx coins height F m i t) :
    Leads p lib t fun t => PutBack V r tx coins height F m t ∨
      i + 1 < tx.body.outputs.val.length ∧ PutLoop V lib cell r tx coins height F m (i + 1) t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, regs, saved, words, F', now⟩ := now
  dsimp only at at_ regs saved words now
  subst at_
  have most : putRoom V i + units scriptLimit ≤ putRoom V tx.body.outputs.val.length := by
    have : putRoom V (i + 1) ≤ putRoom V tx.body.outputs.val.length := Nat.mul_le_mul_right _ lt
    unfold putRoom at this ⊢
    rw [Nat.succ_mul] at this
    omega
  refine (putPoint site now.same regs saved words now.mine).bind ?_
  rintro ⟨pc, u₁, heap₁⟩ ⟨at_, regs₁, u22, u19, saved₁, words₁, since₁, same₁, txid⟩
  dsimp only at at_ regs₁ u22 u19 saved₁ words₁ since₁ same₁ txid
  subst at_
  refine (putPlace cover site lt now.same now.mine ((now.room site.room most).imp fun _ =>
    V.room_heap) regs₁ u22 u19 saved₁ words₁ since₁ same₁ txid).bind ?_
  rintro ⟨pc, u₂, heap₂⟩ ⟨at_, d, src, u10, u15, u14, place, text⟩
  dsimp only at at_ u10 u15 u14 place text
  subst at_
  have small : tx.body.outputs.val[i].scriptPubKey.code.val.length < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (site.short _ (List.getElem_mem lt)) (by decide)
  refine (putScript site small text place u10 u15 u14).bind ?_
  rintro ⟨pc, u₃, heap₃⟩ ⟨at_, place, script⟩
  dsimp only at at_ place script
  subst at_
  exact putCall cover add site lt now place script

/-- The loop adds the coins of all outputs. -/
theorem putAll (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m)
    (site : PutSite V r tx coins height F m) {t : State} {k : Nat}
    (rest : i + k = tx.body.outputs.val.length) (lt : i < tx.body.outputs.val.length)
    (now : PutLoop V lib cell r tx coins height F m i t) :
    Leads p lib t (PutBack V r tx coins height F m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (putRound cover add site lt now).bind ?_
    rintro t (done | ⟨more, now⟩)
    · exact .done done
    · exact ih (by omega) more now

/-- `AddCoins` adds the coins of all outputs of a transaction. -/
theorem leads_addCoins (host : Host p lib cell m) (code : Linked p CoreCoinsRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m)
    (site : PutSite V r tx coins height F m) :
    Leads p lib ⟨coreRV64AddCoinsBase, r, m⟩ (PutBack V r tx coins height F m) := by
  refine (putStart host code site).bind ?_
  rintro t (done | ⟨some, now⟩)
  · exact .done done
  · exact putAll cover add site (Nat.zero_add _) some now

end BtcLean.Impl.ISA.RV64.Chain
