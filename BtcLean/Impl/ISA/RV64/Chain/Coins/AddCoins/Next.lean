import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Start
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
# The end of a round of `AddCoins`

Checked claims:

* `putNext`: the function goes to the next output, or it returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell : Word} {tx : Tx} {coins : UtxoSet} {F F' : List (Word × Nat)}
  {i height : Nat} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the round `i`. -/
theorem putNext (site : PutSite V r tx coins height F m) (lt : i < tx.body.outputs.val.length)
    (regs : PutRegs tx i r u) (saved : PutSaved p lib cell r heap) (words : PutWords r height heap)
    (now : Watching V (r 2 - 16688#64, 16688) (r 10) (putFirst coins tx height (i + 1)) F m
      (putRoom V (i + 1)) F' heap) :
    Leads p lib ⟨coreRV64AddCoinsBase + 326#64, u, heap⟩ fun t =>
      PutBack V r tx coins height F m t ∨
        i + 1 < tx.body.outputs.val.length ∧ PutLoop V lib cell r tx coins height F m
          (i + 1) t := by
  have stack := site.stack
  have count := site.count
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, -⟩ := (site.object.frozen now.same).outputs
  obtain ⟨-, ⟨perOutput, perOutputFixed, inverse⟩, -⟩ := (site.inverses.frozen now.same).words
  obtain ⟨u2, u8, u9, u18, u20, u21, u23, u24, u25, u26, kept⟩ := id regs
  have code' := saved.code .addCoins
  rv_run code' 102 358
  rw [add_sub_cancel_word, count_rows (k := 5) (i := 14757395258967641293)
    (n := tx.body.outputs.val.length) (by decide) (by omega),
    show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
    show BitVec.ofNat 64 (40 * i) + 40#64 = BitVec.ofNat 64 (40 * (i + 1)) from
      (BitVec.ofNat_add ..).symm, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun more => ?_) fun no => ?_
  · refine .done (.inr ⟨more, rfl, ?_, saved, words, F', now⟩)
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · have all : tx.body.outputs.val.length = i + 1 := by omega
    exact (putEnd site saved (by rw [all]; exact now) (by rv_fact) (by rv_keeps)).mono fun _ => .inl

end BtcLean.Impl.ISA.RV64.Chain
