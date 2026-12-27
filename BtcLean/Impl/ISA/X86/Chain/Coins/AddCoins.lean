import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Call
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Place

/-!
# `AddCoins` on x86-64

The function goes over the outputs of a transaction. For each output it builds an outpoint
and a coin in its frame and calls `CCoinsViewCache::AddCoin`.

Checked claims:

* `putRound`: one round of the loop.
* `leads_addCoins`: the machine code of Bitcoin Core v28.0 for x86-64 adds the coins of all
  outputs. The view then stands for the set that the second half of `UtxoSet.applyCore`
  gives.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (putRoom scriptLimit)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {f : Flags} {tx : Tx} {coins : UtxoSet} {F : List (Word × Nat)}
  {i height : Nat} {m : Memory}

/-- One round of the loop. -/
theorem putRound (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (add : AddsCoins V lib fs m) (site : PutSite V r tx coins height F m)
    (lt : i < tx.body.outputs.val.length) {t : State}
    (now : PutLoop V fs r tx coins height F m i t) :
    Leads p lib t fun t => PutBack V r f fs tx coins height F m t ∨
      i + 1 < tx.body.outputs.val.length ∧ PutLoop V fs r tx coins height F m (i + 1) t := by
  obtain ⟨pc, u, g, heap, base⟩ := t
  obtain ⟨at_, same, regs, saved, F', now⟩ := now
  dsimp only at at_ same regs saved now
  subst at_ base
  have most : putRoom V i + units scriptLimit ≤ putRoom V tx.body.outputs.val.length := by
    have : putRoom V (i + 1) ≤ putRoom V tx.body.outputs.val.length := Nat.mul_le_mul_right _ lt
    unfold putRoom at this ⊢
    rw [Nat.succ_mul] at this
    omega
  have whole := now.step.owned site.taken site.off
  refine (putPlace host cover site lt now.same regs saved whole
    ((now.room site.room most).imp fun _ => V.room_heap)).bind ?_
  rintro ⟨pc, u₁, g₁, heap₁, base⟩ ⟨at_, same, d, src, place⟩
  dsimp only at at_ same place
  subst at_ base
  refine (putScript host site lt whole place).bind ?_
  rintro ⟨pc, u₂, g₂, heap₂, base⟩ ⟨at_, same, copied⟩
  dsimp only at at_ same copied
  subst at_ base
  exact putCall host cover add site lt now copied

/-- The loop adds the coins of all outputs. -/
theorem putAll (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (add : AddsCoins V lib fs m) (site : PutSite V r tx coins height F m) {t : State} {k : Nat}
    (rest : i + k = tx.body.outputs.val.length) (lt : i < tx.body.outputs.val.length)
    (now : PutLoop V fs r tx coins height F m i t) :
    Leads p lib t (PutBack V r f fs tx coins height F m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (putRound (f := f) host cover add site lt now).bind ?_
    rintro t (done | ⟨more, now⟩)
    · exact .done done
    · exact ih (by omega) more now

/-- `AddCoins` adds the coins of all outputs of a transaction. -/
theorem leads_addCoins (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (add : AddsCoins V lib fs m)
    (site : PutSite V r tx coins height F m) :
    Leads p lib ⟨coreAMD64AddCoinsBase, r, f, m, fs⟩
      (PutBack V r f fs tx coins height F m) := by
  refine (putStart host code site).bind ?_
  rintro t (done | ⟨some, now⟩)
  · exact .done done
  · exact putAll host cover add site (Nat.zero_add _) some now

end BtcLean.Impl.ISA.X86.Chain
