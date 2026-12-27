import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Start

/-!
# The end of a round of `AddCoins` on x86-64

Checked claims:

* `putNext`: the function goes to the next output, or it returns.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Watching add_sub_cancel_word count_rows putFirst putRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r u : Nat → Word} {f g : Flags} {tx : Tx} {coins : UtxoSet} {F F' : List (Word × Nat)}
  {i height : Nat} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the round `i`. -/
theorem putNext (host : Host p lib fs) (site : PutSite V r tx coins height F m)
    (lt : i < tx.body.outputs.val.length) (regs : PutRegs tx height i r u)
    (saved : PutSaved p fs r m heap)
    (now : Watching V (r 4 - 4760#64, 4760) (r 7) (putFirst coins tx height (i + 1)) F m
      (putRoom V (i + 1)) F' heap) :
    Leads p lib ⟨coreAMD64AddCoinsBase + 486#64, u, g, heap, fs⟩ fun t =>
      PutBack V r f fs tx coins height F m t ∨
        i + 1 < tx.body.outputs.val.length ∧ PutLoop V fs r tx coins height F m (i + 1) t := by
  have stack := site.stack
  have count := site.count
  obtain ⟨header, start, first, last, room, -⟩ := (site.object.frozen now.same).outputs
  obtain ⟨shown, fixed⟩ := header.user
  obtain ⟨u4, u3, u5, u12, u13, u14, u15, df⟩ := regs
  have code' := saved.code .addCoins
  x_run code' 104 525
  have last' : readLE heap (r 6 + 32#64) 8 =
      start + BitVec.ofNat 64 (40 * tx.body.outputs.val.length) := by
    rw [show r 6 + 32#64 = r 6 + 24#64 + 8#64 by bv_omega]
    exact last
  rw [add_sub_cancel_word, count_rows (k := 5) (i := 14757395258967641293)
    (n := tx.body.outputs.val.length) (by decide) (by omega),
    show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
    toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun more => ?_) fun no => ?_
  · refine .done (.inr ⟨more, rfl, rfl, ?_, saved, F', now⟩)
    constructor <;> x_fact
  · have all : tx.body.outputs.val.length = i + 1 := by omega
    exact (putEnd host site saved (by rw [all]; exact now) (by x_fact) (by x_fact)).mono
      fun _ => .inl

end BtcLean.Impl.ISA.X86.Chain
