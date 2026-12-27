import BtcLean.Impl.ISA.RV64.Chain.Coins.NullScan
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.TxScan
import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Regs
import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Scan

/-!
# The start of `UpdateCoins` on x86-64

Checked claims:

* `updateStart`: the function stores its frame and tests for a coinbase. A coinbase spends
  no coins, so only its outputs are left to do.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HandingOver InputAt NullPoint Since add_sub_cancel_word
  applyCore_coinbase changes_copy changes_frozen coinbase_point_iff count_rows empty_copied
  spendFirst taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {f : Flags} {tx : Tx} {coins : UtxoSet} {F : List (Word × Nat)}
  {height : Nat} {m : Memory}

/-- The transaction is not a coinbase. The inputs start at `b`. -/
def UpdateReady (V : CoinView p H) (fs b : Word) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreAMD64UpdateCoinsBase + 99#64) fs fun u heap => u 4 = r 4 - 120#64 ∧
    u 1 = BitVec.ofNat 64 tx.body.inputs.val.length ∧ u 3 = r 7 ∧ u 5 = r 2 ∧ u 12 = b ∧
    u 15 = b + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) ∧ u 14 = r 6 ∧
    (u 8).setWidth 32 = (r 1).setWidth 32 ∧ Forward u ∧ UpdateSaved p fs r m heap ∧
    Copy m heap (r 2) (r 2) 24 ∧
    HandingOver V (updateRanges r) (r 6) coins F m 0 F [] heap

set_option maxRecDepth 65536 in
/-- The start of the function. -/
theorem updateStart (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (add : AddsCoins V lib fs m)
    (site : UpdateSite V r tx coins height F m) :
    Leads p lib ⟨coreAMD64UpdateCoinsBase, r, f, m, fs⟩ fun t =>
      UpdateBack V r f fs tx coins height F m t ∨ ¬tx.Coinbase ∧
        UpdateReady V fs (readLE m (r 7) 8) r tx coins F m t := by
  replace add : Unit → AddsCoins V lib fs m := fun _ => add
  have stack := site.stack
  have df := site.df
  have top := site.top
  obtain ⟨header, start, first, last, room, rows⟩ := site.object.inputs
  obtain ⟨shown, fixed⟩ := header.user
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .updateCoins
  replace rows := fun _ : Unit => rows
  x_run code' 99 727
  refine leads_pause (known := fun mid => Changes [(r 4 - 64#64, 64)] m mid ∧
    UpdateSaved p fs r m mid) ⟨by region, ?_⟩ ?_
  · constructor <;> x_fact
  rintro mid ⟨stores, saved⟩
  have part : Part (r 4 - 64#64, 64) (r 4 - 65704#64, 65712) := by region
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have now := (HandingOver.start site.taken site.off site.view).beside (B := []) (Since.changes
    stores (by simpa using taken_part (site.taken _ (.head _)) part)) still (by
      simpa using .inl part) (by simp) (by simp)
  have header : Copy m mid (r 2) (r 2) 24 := changes_copy stores (by
    simpa using site.gap.mono part)
  replace rows := (rows ()).frozen still
  have coinbase := coinbase_point_iff rows
  have many := site.many
  unfold largeLimit at many
  have low : (((r 1).setWidth 32).setWidth 64).setWidth 32 = (r 1).setWidth 32 := by
    generalize r 1 = x
    bv_decide
  clear stores still code'
  have code' := saved.code .updateCoins
  replace now := fun _ : Unit => now
  replace header := fun _ : Unit => header
  rw [add_sub_cancel_word]
  by_cases one : tx.body.inputs.val.length = 1
  · obtain ⟨shown', fixed'⟩ : Shown (reads p) 8 (start, 104) ∧ Fixed (writes p) (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record.user
    refine leads_branch (fun _ => ?_) fun no => absurd (by rw [one]) no
    x_run code' 727
    refine (updateScan (b := start) saved.code shown' (by x_fact) (by x_fact) (by x_fact)).bind
      ?_
    rintro ⟨pc, q, g, out, base⟩ ⟨rfl, same, kept, q1, answer⟩
    dsimp only at same kept q1 answer ⊢
    subst base
    rcases answer with ⟨null, rfl⟩ | ⟨other, rfl⟩
    · have is := coinbase.mpr ⟨one, null⟩
      have undo : RV64.Chain.UndoMade (user p) H (r 2) tx coins [] out :=
        .inl ⟨is, rfl, empty_copied (header ()) site.empty⟩
      refine Leads.mono (show Leads p lib _ (UpdateBack V r f fs tx coins height F m) from ?_)
        fun _ => .inl
      exact updateEnd host cover (add ()) site saved (now ()) (Nat.zero_le _) undo
        (applyCore_coinbase (site.none is)) (fun no => absurd is no) (by x_fact) (by x_fact)
        (by x_fact) (by rw [kept 8 (by decide)]; exact low) (by x_fact)
    · refine .done (.inr ⟨fun yes => other (coinbase.mp yes).2, rfl, rfl, by x_fact,
        by rw [one]; exact q1, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
        by dsimp only; rw [kept 8 (by decide)]; exact low, by x_fact, saved, header (), now ()⟩)
  · refine leads_branch (fun yes => absurd ?_ one) fun _ => ?_
    · have := congrArg BitVec.toNat yes
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code' 99
    rw [toInt_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rw [count_rows (k := 13) (i := 5675921253449092805) (n := tx.body.inputs.val.length)
      (by decide) (by omega)]
    refine .done (.inr ⟨fun yes => one (coinbase.mp yes).1, rfl, rfl, by x_fact, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by dsimp only; x_fact, by x_fact, saved, header (), now ()⟩)

end BtcLean.Impl.ISA.X86.Chain
