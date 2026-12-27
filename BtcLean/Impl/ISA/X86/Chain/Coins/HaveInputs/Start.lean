import BtcLean.Impl.ISA.RV64.Chain.Coins.NullScan
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.X86.Chain.Coins.HaveInputs.Saved
import BtcLean.Impl.ISA.X86.Chain.Coins.HaveInputs.Scan
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The start and the end of `HaveInputs` on x86-64

Checked claims:

* `haveStart`: the function returns true for a coinbase and for a transaction without
  inputs. Otherwise it goes over the inputs.
* `haveEnd`: the end of the function gives the answer to the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Watching add_sub_cancel_word changes_frozen coinbase_point_iff
  ofNat_zero taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r u : Nat → Word} {f g : Flags} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {spent cost : Nat} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem haveEnd {all : Bool} (host : Host p lib fs) (site : HaveSite V r tx utxos F m)
    (saved : HaveSaved p fs r m heap)
    (now : Watching V (r 4 - 65576#64, 65576) (r 7) utxos F m spent F' heap)
    (few : spent ≤ cost) (u4 : u 4 = r 4 - 56#64) (df : Forward u)
    (kept : u 15 = r 15) (u0 : u 0 = if all then 1#64 else 0#64) :
    Leads p lib ⟨coreAMD64HaveInputsBase + 178#64, u, g, heap, fs⟩
      (HaveBack V r f fs utxos F cost all m) := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨back, s14, s13, s12, s5, s3, sg, code⟩ := id saved
  have code' := code .haveInputs
  replace now := fun _ : Unit => now
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) (now ()).step.keeps
    ⟨by x_fact, (now ()).step.less (fun _ => V.room_less) few, F', (now ()).grown, (now ()).view⟩

/-- The function goes over the inputs. -/
def HaveReady (V : CoinView p H) (fs : Word) (r : Nat → Word) (b : Word) (utxos : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreAMD64HaveInputsBase + 72#64) fs fun u heap => u 4 = r 4 - 56#64 ∧ Forward u ∧
    u 15 = r 15 ∧ u 1 = b ∧ u 2 = 0#64 ∧ u 12 = 0#64 ∧ u 13 = r 6 ∧ u 14 = r 7 ∧
      HaveSaved p fs r m heap ∧ Watching V (r 4 - 65576#64, 65576) (r 7) utxos F m 0 F heap

set_option maxRecDepth 65536 in
/-- The coinbase test at the start of the function. -/
theorem haveStart (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m)
    (site : HaveSite V r tx utxos F m) :
    Leads p lib ⟨coreAMD64HaveInputsBase, r, f, m, fs⟩ fun t =>
      HaveBack V r f fs utxos F cost true m t ∧ (tx.Coinbase ∨ tx.body.inputs.val.length = 0) ∨
        HaveReady V fs r (readLE m (r 6) 8) utxos F m t ∧ ¬tx.Coinbase ∧
          0 < tx.body.inputs.val.length := by
  have ⟨link, df, stack, top, taken, off, object, view, small, _⟩ := site
  obtain ⟨header, start, first, last, room, rows⟩ := object.inputs
  obtain ⟨shown, fixed⟩ := header.user
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .haveInputs
  rw [first]
  replace rows := fun _ : Unit => rows
  x_run code' 72 224
  refine leads_pause (known := fun mid => Changes [(r 4 - 56#64, 56)] m mid ∧
    HaveSaved p fs r m mid) ⟨by region, ?_⟩ ?_
  · constructor <;> x_fact
  rintro mid ⟨stores, saved⟩
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have most : Part (r 4 - 65576#64, 65576) (r 4 - 65576#64, 65584) := by region
  have now := Watching.start (Q := (r 4 - 56#64, 56)) (S := (r 4 - 65576#64, 65576))
    (taken_part taken most) (fun f mem => (off f mem).mono_right most) view stores still (by region)
  replace rows := (rows ()).frozen still
  have coinbase := coinbase_point_iff rows
  clear stores still view first last code'
  have finish (q : Nat → Word) (g : Flags) (none : tx.Coinbase ∨ tx.body.inputs.val.length = 0)
      (q4 : q 4 = r 4 - 56#64) (df : Forward q) (kept : q 15 = r 15) :
      Leads p lib ⟨coreAMD64HaveInputsBase + 304#64, q, g, mid, fs⟩ fun t =>
        HaveBack V r f fs utxos F cost true m t ∧
            (tx.Coinbase ∨ tx.body.inputs.val.length = 0) ∨
          HaveReady V fs r start utxos F m t ∧ ¬tx.Coinbase ∧ 0 < tx.body.inputs.val.length := by
    have code' := saved.code .haveInputs
    x_run code' 178
    exact (haveEnd (all := true) host site saved now (Nat.zero_le _) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact; rfl)).mono fun _ done => .inl ⟨done, none⟩
  have code' := saved.code .haveInputs
  rw [add_sub_cancel_word]
  replace now := fun _ : Unit => now
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have one : tx.body.inputs.val.length = 1 := by
      have := congrArg BitVec.toNat yes
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    obtain ⟨shown', fixed'⟩ : Shown (reads p) 8 (start, 104) ∧ Fixed (writes p) (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record.user
    x_run code' 267
    refine (haveScan saved.code shown' (by x_fact) (by x_fact) (by x_fact)).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨rfl, rfl, kept, ⟨rfl, other, q12, q2⟩ | ⟨rfl, null⟩⟩
    all_goals dsimp only at kept
    · exact .done (.inr ⟨⟨rfl, rfl, by x_fact, by x_fact, by x_fact, by x_fact, q2, q12,
        by x_fact, by x_fact, saved, now ()⟩, fun yes => other (coinbase.mp yes).2, by omega⟩)
    · exact finish _ _ (.inl (coinbase.mpr ⟨one, null⟩)) (by x_fact) (by x_fact) (by x_fact)
  · have plain : ¬tx.Coinbase := fun yes => no (by rw [(coinbase.mp yes).1])
    x_run code' 72 304
    refine leads_branch (fun yes => ?_) fun some => ?_
    · have empty : tx.body.inputs.val.length = 0 := by
        have := ofNat_zero (by omega) yes
        omega
      exact finish _ _ (.inr empty) (by x_fact) (by x_fact) (by x_fact)
    · x_run code' 72
      refine .done (.inr ⟨⟨rfl, rfl, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
        by x_fact, by x_fact, by x_fact, saved, now ()⟩, plain,
          Nat.pos_of_ne_zero fun empty => some ?_⟩)
      rw [empty]

end BtcLean.Impl.ISA.X86.Chain
