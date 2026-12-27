import BtcLean.Impl.ISA.Core.Count
import BtcLean.Impl.ISA.RV64.Chain.Coins.NullScan
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.X86.Chain.Coins.Viewing
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.HashScan
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.Site

/-!
# The start and the end of `GetP2SHSigOpCount` on x86-64

The function returns 0 for a coinbase. Otherwise it goes over the inputs.

Checked claims:

* `hashStart`: the function returns 0, or it goes on with a transaction that is
  not a coinbase and has inputs.
* `hashEnd`: the end of the function gives the count to the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spread Through add_sub_cancel_word changes_frozen
  coinbase_point_iff ofNat_zero)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r u : Nat → Word} {f g : Flags} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {n spent cost : Nat} {m heap : Memory}

/-- What the function returns: the low half of the count `n`. -/
def HashBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (utxos : UtxoSet)
    (F : List (Word × Nat)) (cost n : Nat) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64GetP2SHSigOpCountBase, r, f, m, fs⟩ (F ++ [(r 4 - 65640#64, 65640)])
    fun q heap => q 0 = zx (word n) ∧
      Through H (V.room (r 6)) F [(r 4 - 65640#64, 65640)] cost m heap ∧
        ∃ F', Spread H m F F' ∧ V.holds (r 6) utxos F' heap

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem hashEnd (host : Host p lib fs) (site : CostSite V r 65640 tx utxos coins F m)
    (now : Viewing V fs r 65640 (r 6) utxos F m spent F' heap) (few : spent ≤ cost)
    (u4 : u 4 = r 4 - 88#64) (df : Forward u)
    (count : readLE heap (r 4 - 76#64) 4 = zx (word n)) :
    Leads p lib ⟨coreAMD64GetP2SHSigOpCountBase + 288#64, u, g, heap, fs⟩
      (HashBack V r f fs utxos F cost n m) := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, callees, back, s15, s14, s13, s12, s5, s3, sg⟩ := id now.saved
  have code' := code .getP2SHSigOpCount
  replace now := fun _ : Unit => now
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) (now ()).step.keeps
    ⟨by x_fact, (now ()).step.less (fun _ => V.room_less) few, F', (now ()).grown, (now ()).view⟩

/-- The function goes over the inputs. -/
def HashReady (V : CoinView p H) (fs : Word) (r : Nat → Word) (b : Word) (utxos : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreAMD64GetP2SHSigOpCountBase + 69#64) fs fun u heap => u 4 = r 4 - 88#64 ∧
    u 13 = r 7 ∧ u 14 = r 6 ∧ u 2 = b ∧ Forward u ∧
      Viewing V fs r 65640 (r 6) utxos F m 0 F heap

set_option maxRecDepth 65536 in
/-- The coinbase test at the start of the function. -/
theorem hashStart (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m)
    (site : CostSite V r 65640 tx utxos coins F m) :
    Leads p lib ⟨coreAMD64GetP2SHSigOpCountBase, r, f, m, fs⟩ fun t =>
      HashBack V r f fs utxos F cost 0 m t ∧ (tx.Coinbase ∨ tx.body.inputs.val.length = 0) ∨
        HashReady V fs r (readLE m (r 7) 8) utxos F m t ∧ ¬tx.Coinbase ∧
          0 < tx.body.inputs.val.length := by
  have ⟨link, df, stack, top, taken, off, object, view, found, small, _⟩ := site
  obtain ⟨header, start, first, last, room, rows⟩ := object.inputs
  obtain ⟨shown, fixed⟩ := header.user
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getP2SHSigOpCount
  rw [first]
  replace rows := fun _ : Unit => rows
  x_run code' 69 208
  refine leads_pause (known := fun mid => Changes [(r 4 - 88#64, 88)] m mid ∧
    InputSaved p fs r m mid) ⟨by region, ?_⟩ ?_
  · constructor <;> x_fact
  rintro mid ⟨stores, saved⟩
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have now := Viewing.start (V := V) taken off (by region) view stores still (by region) saved
  replace rows := (rows ()).frozen still
  have coinbase := coinbase_point_iff rows
  clear stores still view first last code'
  have finish (q : Nat → Word) (g : Flags) (none : tx.Coinbase ∨ tx.body.inputs.val.length = 0)
      (q4 : q 4 = r 4 - 88#64) (df : Forward q) :
      Leads p lib ⟨coreAMD64GetP2SHSigOpCountBase + 275#64, q, g, mid, fs⟩ fun t =>
        HashBack V r f fs utxos F cost 0 m t ∧ (tx.Coinbase ∨ tx.body.inputs.val.length = 0) ∨
          HashReady V fs r start utxos F m t ∧ ¬tx.Coinbase ∧ 0 < tx.body.inputs.val.length := by
    have code' := saved.code .getP2SHSigOpCount
    replace now := fun _ : Unit => now
    x_run code' 288
    refine leads_pause (known := fun out => Changes [(r 4 - 76#64, 4)] mid out ∧
      readLE out (r 4 - 76#64) 4 = 0#64) ⟨by region, by x_fact; rfl⟩ ?_
    rintro out ⟨stores, zero⟩
    exact (hashEnd (n := 0) host site ((now ()).below host stack stores (by region) (by region))
      (Nat.zero_le _) (by x_fact) (by x_fact) zero).mono fun _ done => .inl ⟨done, none⟩
  have code' := saved.code .getP2SHSigOpCount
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
    x_run code' 251
    refine (hashScan saved.code shown' (by x_fact) (by x_fact)).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨rfl, rfl, kept, ⟨rfl, other⟩ | ⟨rfl, zeros, -⟩⟩
    all_goals dsimp only at kept
    all_goals have q4 : q 4 = r 4 - 88#64 := by x_fact
    all_goals have q13 : q 13 = r 7 := by x_fact
    all_goals have q14 : q 14 = r 6 := by x_fact
    all_goals have q2 : q 2 = start := by x_fact
    all_goals have df : Forward q := by x_fact
    · exact .done (.inr ⟨⟨rfl, rfl, q4, q13, q14, q2, df, now ()⟩,
        fun yes => other (coinbase.mp yes).2.1, by omega⟩)
    · x_run code' 69 275
      simp only [ones_four]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · exact finish _ _ (.inl (coinbase.mpr ⟨one, zeros, yes⟩)) (by x_fact) (by x_fact)
      · exact .done (.inr ⟨⟨rfl, rfl, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
          now ()⟩, fun yes => no (coinbase.mp yes).2.2, by omega⟩)
  · have plain : ¬tx.Coinbase := fun yes => no (by rw [(coinbase.mp yes).1])
    x_run code' 69 275
    refine leads_branch (fun yes => ?_) fun some => ?_
    · have empty : tx.body.inputs.val.length = 0 := by
        have := ofNat_zero (by omega) yes
        omega
      exact finish _ _ (.inr empty) (by x_fact) (by x_fact)
    · refine .done (.inr ⟨⟨rfl, rfl, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
        now ()⟩, plain, Nat.pos_of_ne_zero fun empty => some ?_⟩)
      rw [empty]

end BtcLean.Impl.ISA.X86.Chain
