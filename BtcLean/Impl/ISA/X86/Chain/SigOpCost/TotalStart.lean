import BtcLean.Impl.ISA.RV64.Chain.Coins.NullScan
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.X86.Chain.LegacySigOps
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.HashScan
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.TotalRegs

/-!
# The start of `GetTransactionSigOpCost` on x86-64

Checked claims:

* `four_counts`: a shift of 32 bits gives four times a count.
* `totalStart`: the function returns four times the legacy count of a coinbase. For
  another transaction it goes on.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (add_sub_cancel_word changes_frozen coinbase_point_iff)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {f : Flags} {flags : Script.Flags} {tx : Tx} {utxos : UtxoSet}
  {coins : List Coin} {F : List (Word × Nat)} {n cost : Nat} {m : Memory}

/-- Four times a count with 32 bits. -/
theorem four_counts (small : 4 * n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (zx (word n) <<< 2)) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [zx, word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The legacy count and the coinbase test at the start of the function. -/
theorem totalStart (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m)
    (total : TotalSite V r flags tx utxos coins F m) :
    Leads p lib ⟨coreAMD64GetTransactionSigOpCostBase, r, f, m, fs⟩ fun t =>
      TotalBack V r f fs utxos F cost (4 * tx.legacySigOpCount) m t ∧ tx.Coinbase ∨
        TotalAt V fs r (readLE m (r 7) 8) tx utxos F m 81#64 (4 * tx.legacySigOpCount) 0 t ∧
          ¬tx.Coinbase := by
  have ⟨link, df, stack, top, taken, off, object, view, found, small, _⟩ := total.site
  have legacy := total.legacy
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getTransactionSigOpCost
  replace object := fun _ : Unit => object
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 96)] m mid ∧
    InputSaved p fs r m mid ∧ readLE mid (r 4 - 96#64) 8 = 4645778#64 ∧
      readLE mid (r 4 - 80#64) 8 = r 6) ⟨by region, ?_, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro mid ⟨stores, saved, ret, slot⟩
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have now := Viewing.start (V := V) taken off (by region) view stores still (by region) saved
  replace object := (object ()).frozen still
  clear stores still view code' code callees
  have callees := now.saved.callees
  x_call (leads_legacySigOpCount (tx := tx) host) with q out changes result
  rw [show r 4 + 18446744073709551288#64 = r 4 - 328#64 by bv_omega] at changes
  replace slot : readLE out (r 4 - 80#64) 8 = r 6 := by x_fact
  replace now := now.below host stack changes (by region) (by region)
  clear changes ret object callees
  obtain ⟨header, start, first, last, room, rows⟩ := (total.site.object.frozen now.same).inputs
  have begin_ := total.site.object.inputs.header.first now.same 8 (by decide)
  obtain ⟨shown, fixed⟩ := header.user
  have coinbase := coinbase_point_iff rows
  rw [← begin_, first]
  have q4 : q 4 = r 4 - 88#64 := by x_fact
  have q13 : q 13 = ((r 2).setWidth 32).setWidth 64 := by x_fact
  have q14 : q 14 = r 7 := by x_fact
  replace now := fun _ : Unit => now
  replace rows := fun _ : Unit => rows
  have code' := (now ()).saved.code .getTransactionSigOpCost
  x_run code' 81
  rw [four_counts legacy, add_sub_cancel_word]
  have small := total.site.count
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have one : tx.body.inputs.val.length = 1 := by
      have := congrArg BitVec.toNat yes
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    obtain ⟨shown', fixed'⟩ : Shown (reads p) 8 (start, 104) ∧ Fixed (writes p) (start, 104) := by
      have := (rows ()).at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record.user
    x_run code' 331
    refine (costScan (now ()).saved.code shown' (by x_fact) (by x_fact)).bind ?_
    rintro ⟨_, w, g, _, _⟩ ⟨rfl, rfl, kept, ⟨rfl, other⟩ | ⟨rfl, zeros, -⟩⟩
    all_goals dsimp only at kept
    all_goals have regs : TotalRegs (4 * tx.legacySigOpCount) r w := by constructor <;> x_fact
    all_goals have w2 : w 2 = start := by x_fact
    all_goals have w6 : w 6 = start + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) := by x_fact
    · exact .done (.inr ⟨⟨rfl, rfl, regs, w2, w6, slot, F, now ()⟩,
        fun yes => other (coinbase.mp yes).2.1⟩)
    · have ⟨w4, w12, w13, w14, df⟩ := regs
      x_run code' 81 203
      simp only [ones_four]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · x_run code' 203
        exact (totalEnd host total.site (now ()) (Nat.zero_le _) (by x_fact) (by x_fact)
          (by x_fact)).mono fun _ done => .inl ⟨done, coinbase.mpr ⟨one, zeros, yes⟩⟩
      · exact .done (.inr ⟨⟨rfl, rfl, regs, w2, w6, slot, F, now ()⟩,
          fun yes => no (coinbase.mp yes).2.2⟩)
  · refine .done (.inr ⟨⟨rfl, rfl, ?_, by x_fact, by x_fact, slot, F, now ()⟩,
      fun yes => no (by rw [(coinbase.mp yes).1])⟩)
    constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
