import BtcLean.Impl.ISA.RV64.Chain.Coins.NullScan
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.TxScan
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Regs
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Scan

/-!
# The start and the end of `AddCoins` on x86-64

Checked claims:

* `putEnd`: the function returns.
* `putFlag`: the function stores its frame and finds out whether the transaction is a
  coinbase.
* `putStart`: it goes to the first output, or it returns when there are no outputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (NullPoint Since Watching add_sub_cancel_word baseFlag changes_copy
  changes_frozen coinbase_point_iff ofNat_zero putFirst putFirst_zero putRoom taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r u : Nat → Word} {f g : Flags} {tx : Tx} {coins : UtxoSet} {F F' : List (Word × Nat)}
  {height : Nat} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem putEnd (host : Host p lib fs) (site : PutSite V r tx coins height F m)
    (saved : PutSaved p fs r m heap)
    (now : Watching V (r 4 - 4760#64, 4760) (r 7)
      (putFirst coins tx height tx.body.outputs.val.length) F m
      (putRoom V tx.body.outputs.val.length) F' heap)
    (u4 : u 4 = r 4 - 248#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64AddCoinsBase + 525#64, u, g, heap, fs⟩
      (PutBack V r f fs tx coins height F m) := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨back, s15, s14, s13, s12, s5, s3, sg, code⟩ := id saved
  have code' := code .addCoins
  replace now := fun _ : Unit => now
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) (now ()).step.keeps
    ⟨(now ()).step, F', (now ()).grown, (now ()).view⟩

/-- The function has stored its frame and knows whether the transaction is a coinbase. -/
def PutReady (V : CoinView p H) (fs : Word) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreAMD64AddCoinsBase + 75#64) fs fun u heap => u 4 = r 4 - 248#64 ∧ u 3 = r 6 ∧
    u 12 = r 7 ∧ u 13 = baseFlag tx ∧ u 14 = BitVec.ofNat 64 height ∧ (u 15).setWidth 8 = 0#8 ∧
    Forward u ∧ PutSaved p fs r m heap ∧
    Watching V (r 4 - 4760#64, 4760) (r 7) coins F m 0 F heap

set_option maxRecDepth 65536 in
/-- The coinbase test at the start of the function. -/
theorem putFlag (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m)
    (site : PutSite V r tx coins height F m) :
    Leads p lib ⟨coreAMD64AddCoinsBase, r, f, m, fs⟩ (PutReady V fs r tx coins height F m) := by
  obtain ⟨link, df, stack, top, taken, off, view, object, tall, high, unchecked, -, -, -, -,
    -⟩ := site
  obtain ⟨header, start, first, last, room, rows⟩ := object.inputs
  obtain ⟨shown, fixed⟩ := header.user
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .addCoins
  replace rows := fun _ : Unit => rows
  x_run code' 75 683
  refine leads_pause (known := fun mid => Changes [(r 4 - 64#64, 64)] m mid ∧
    PutSaved p fs r m mid) ⟨by region, ?_⟩ ?_
  · constructor <;> x_fact
  rintro mid ⟨stores, saved⟩
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have most : Part (r 4 - 4760#64, 4760) (r 4 - 4760#64, 4768) := by region
  have now := Watching.start (Q := (r 4 - 64#64, 64)) (S := (r 4 - 4760#64, 4760))
    (taken_part taken most) (fun f mem => (off f mem).mono_right most) view stores still (by region)
  replace rows := (rows ()).frozen still
  have coinbase := coinbase_point_iff rows
  clear stores still view code'
  have code' := saved.code .addCoins
  replace now := fun _ : Unit => now
  rw [first, last] at *
  have low : (((r 1).setWidth 32).setWidth 64).setWidth 8 = 0#8 := by
    rw [← unchecked]
    generalize r 1 = x
    bv_decide
  by_cases one : tx.body.inputs.val.length = 1
  · obtain ⟨shown', fixed'⟩ : Shown (reads p) 8 (start, 104) ∧ Fixed (writes p) (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record.user
    rw [add_sub_cancel_word]
    refine leads_branch (fun _ => ?_) fun no => absurd (by rw [one]) no
    x_run code' 723
    refine (putScan (b := start) saved.code shown' (by x_fact) (by x_fact) (by x_fact)
      (by x_fact)).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨rfl, rfl, kept, rfl, answer⟩
    dsimp only at kept answer
    refine reached ⟨by x_fact, by x_fact, by x_fact, ?_, by x_fact,
      by rw [kept 15 (by decide)]; exact low, by x_fact, saved,
      now ()⟩
    unfold baseFlag
    rcases answer with ⟨null, flag⟩ | ⟨other, flag⟩
    · rwa [ite_eq_left (coinbase.mpr ⟨one, null⟩)]
    · rwa [ite_eq_right fun yes => other (coinbase.mp yes).2]
  · rw [add_sub_cancel_word]
    refine leads_branch (fun yes => absurd ?_ one) fun _ => ?_
    · have := congrArg BitVec.toNat yes
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    refine reached ⟨by x_fact, by x_fact, by x_fact, ?_, by x_fact, low, by x_fact, saved,
      now ()⟩
    rw [baseFlag, ite_eq_right fun yes => one (coinbase.mp yes).1]
    x_fact

set_option maxRecDepth 65536 in
/-- The function goes to the first output, or it returns. -/
theorem putStart (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m)
    (site : PutSite V r tx coins height F m) :
    Leads p lib ⟨coreAMD64AddCoinsBase, r, f, m, fs⟩ fun t =>
      PutBack V r f fs tx coins height F m t ∨
        0 < tx.body.outputs.val.length ∧ PutLoop V fs r tx coins height F m 0 t := by
  refine (putFlag host code site).bind ?_
  rintro ⟨_, u, g, heap, _⟩ ⟨rfl, rfl, u4, u3, u12, u13, u14, u15, df, saved, now⟩
  dsimp only at u4 u3 u12 u13 u14 u15 df saved now
  have stack := site.stack
  obtain ⟨header, start, first, last, room, -⟩ := (site.object.frozen now.same).outputs
  obtain ⟨shown, fixed⟩ := header.user
  have code' := saved.code .addCoins
  replace now := fun _ : Unit => now
  x_run code' 104 525
  refine leads_pause (known := fun mid => Changes [(r 4 - 224#64, 8)] heap mid)
    (by region) ?_
  rintro mid stores
  have part : Part (r 4 - 224#64, 8) (r 4 - 4760#64, 4760) := by region
  have own : H.Owned heap (r 4 - 224#64) 8 := taken_part (now ()).mine part
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have saved' := saved.copied host still (changes_copy stores (by simpa using by region))
  have now' := (now ()).beside (Since.changes stores (by simpa using own)) still
    (by simpa using part)
  have code' := saved'.code .addCoins
  by_cases empty : tx.body.outputs.val.length = 0
  · refine leads_branch (fun _ => ?_) fun no => absurd (by rw [empty]; exact BitVec.add_zero _) no
    have all : putFirst coins tx height tx.body.outputs.val.length = coins := by rw [empty]; rfl
    have none : putRoom V tx.body.outputs.val.length = 0 := by
      rw [empty, putRoom, Nat.zero_mul]
    exact (putEnd host site saved' (by rw [all, none]; exact now') (by x_fact) (by x_fact)).mono
      fun _ => .inl
  · refine leads_branch (fun yes => absurd ?_ empty) fun _ => ?_
    · have := ofNat_zero (n := 40 * tx.body.outputs.val.length) (by omega) (by
        rw [← add_sub_cancel_word start (BitVec.ofNat 64 (40 * tx.body.outputs.val.length)), yes,
          BitVec.sub_self])
      omega
    x_run code' 104
    have zero : putRoom V 0 = 0 := Nat.zero_mul _
    refine .done (.inr ⟨Nat.pos_of_ne_zero empty, rfl, rfl, ?_, saved', F, ?_⟩)
    · constructor <;> x_fact
    · rw [putFirst_zero, zero]
      exact now'

end BtcLean.Impl.ISA.X86.Chain
