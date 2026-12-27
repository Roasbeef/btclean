import BtcLean.Impl.ISA.X86.Chain.Coins.FetchCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.HaveInputs.Regs
import BtcLean.Impl.ISA.X86.Chain.Coins.WatchSite
import BtcLean.Impl.ISA.X86.Chain.RecordIndex

/-!
# One input in `HaveInputs` on x86-64

The compiler has put `HaveCoin` into the loop. It asks for the entry of the cache and
looks at the amount of its coin.

Checked claims:

* `haveRound`: the function returns the answer, or it goes on with the next input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (FirstHeld InputAt Since Watching add_sub_cancel_word all_held
  changes_frozen count_rows one_missing taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs b : Word} {r : Nat → Word} {f : Flags} {tx : Tx} {utxos : UtxoSet}
  {F : List (Word × Nat)} {i : Nat} {m : Memory}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem haveRound (host : Host p lib fs) (fetch : FetchesCoins V lib fs m)
    (site : HaveSite V r tx utxos F m) (plain : ¬tx.Coinbase)
    (lt : i < tx.body.inputs.val.length) (start : readLE m (r 6) 8 = b) {t : State}
    (now : HaveLoop V fs r b tx utxos F m i t) :
    Leads p lib t fun t =>
      HaveBack V r f fs utxos F (tx.body.inputs.val.length * V.cost)
        (tx.inputCoins? utxos).isSome m t ∨
      i + 1 < tx.body.inputs.val.length ∧ HaveLoop V fs r b tx utxos F m (i + 1) t := by
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, regs, u1, u2, held, saved, F', now⟩ := now
  dsimp only at at_ tls regs u1 u2 saved now
  subst at_
  obtain rfl := tls.symm
  have stack := site.stack
  have small := site.count
  have record {out : Memory} (same : Frozen (user p) m out) :
      InputAt (user p) (b + BitVec.ofNat 64 (104 * i)) tx.body.inputs.val[i] out := by
    obtain ⟨-, s, first, -, -, rows⟩ := site.object.inputs
    obtain rfl : s = b := first.symm.trans start
    exact (rows.at lt).frozen same
  have ⟨u4, u3, u5, u12, u13, u14, u15, df⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨table, tableShown, tableAt, entryShown, entry⟩ := V.virtual now.view
  replace tableShown : Shown (reads p) 8 (r 7, 8) := tableShown
  replace entryShown : Shown (reads p) 8 (table + 8#64, 8) := entryShown
  have code' := saved.code .haveInputs
  x_run code' 216
  x_run code'
  rw [record_offset]
  have low : Part (r 4 - 64#64, 8) (r 4 - 65576#64, 65576) := by region
  refine leads_pause (known := fun mid => Changes [(r 4 - 64#64, 8)] heap mid ∧
    readLE mid (r 4 - 64#64) 8 = 6953243#64) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, ret⟩
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  replace saved := saved.copied host still
    ((Since.changes (H := H) stores (by simpa using taken_part now.mine low)).copy
      (taken_part (now.step.owned site.taken site.off) (by region)) (by simpa using by region))
  replace now := now.beside (Since.changes (H := H) stores
    (by simpa using taken_part now.mine low)) still (by simpa using low)
  clear stores still low code' regs tableShown tableAt entryShown entry table
  have row := record now.same
  have most : (i + 1) * V.cost ≤ tx.body.inputs.val.length * V.cost := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at most
  have below : r 4 - 64#64 - 65512#64 = r 4 - 65576#64 := by rw [BitVec.sub_sub]; rfl
  refine leads_fetch (o := tx.body.inputs.val[i].prevout) fetch now.same (watch_site
    (total := tx.body.inputs.val.length * V.cost) now
    (by simp only [↓readPut]; rw [show r 4 + 18446744073709551552#64 = r 4 - 64#64 by bv_omega,
      below]; region)
    (by simp only [↓readPut]; rw [show r 4 + 18446744073709551552#64 = r 4 - 64#64 by bv_omega,
      below]; region) ?_ (by x_fact) ?_ (by x_fact) ?_ ?_ site.room most) keep ?_
  all_goals simp only [↓readPut]
  · rw [show r 4 + 18446744073709551552#64 = r 4 - 64#64 by bv_omega, ret]
    x_side
  · rw [show r 4 + 18446744073709551552#64 = r 4 - 64#64 by bv_omega]
    region
  · exact row.point
  · exact fun x hit => row.record.fixed x (Part.head (by decide) x hit)
  rw [show r 4 + 18446744073709551552#64 = r 4 - 64#64 by bv_omega, below]
  intro q g out F'' q4 kept df still step grown view shown
  rw [ret]
  have frame : Part (r 4 - 48#64, 56) (r 4 - 65576#64, 65584) := by region
  have inside : Part (r 4 - 65576#64, 65512) (r 4 - 65576#64, 65576) := by region
  replace saved := saved.after host site now step still (by simpa using by region)
  replace now := now.access step still grown view (by simpa using inside)
  have regs : HaveRegs i r q := by constructor <;> x_fact
  clear kept ret row step still grown view frame inside u4 u3 u5 u12 u13 u14 u15 u1 u2
  have ⟨u4, u3, u5, u12, u13, u14, u15, _⟩ := regs
  have code' := saved.code .haveInputs
  generalize q0 : q 0 = a at shown
  have missing (none : utxos.lookup tx.body.inputs.val[i].prevout = none) (x : Nat → Word)
      (g : Flags) (x4 : x 4 = r 4 - 56#64) (dfx : Forward x) (x15 : x 15 = r 15) :
      Leads p lib ⟨coreAMD64HaveInputsBase + 176#64, x, g, out, fs⟩ fun t =>
        HaveBack V r f fs utxos F (tx.body.inputs.val.length * V.cost)
          (tx.inputCoins? utxos).isSome m t ∨
        i + 1 < tx.body.inputs.val.length ∧ HaveLoop V fs r b tx utxos F m (i + 1) t := by
    x_run code' 178
    rw [one_missing plain lt none]
    exact (haveEnd (all := false) host site saved now most (by x_fact) (by x_fact) (by x_fact)
      (by x_fact; rfl)).mono fun _ => .inl
  x_run code' 176 96
  rcases shown with ⟨zero, none⟩ | ⟨some, -, coin⟩
  · rw [ite_eq_left zero]
    exact missing none _ _ (by x_fact) (by x_fact) (by x_fact)
  rw [ite_eq_right some]
  cases found : utxos.lookup tx.body.inputs.val[i].prevout with
  | none =>
    rw [found] at coin
    obtain ⟨object, -, value⟩ := coin
    have object : Shown (reads p) 8 (a + 72#64, 48) := object
    have first : readLE out (a + 72#64) 8 = 18446744073709551615#64 := value
    x_run code' 176
    exact missing found _ _ (by x_fact) (by x_fact) (by x_fact)
  | some coin₁ =>
    rw [found] at coin
    obtain ⟨s, coin, -⟩ := coin
    have object : Shown (reads p) 8 (a + 72#64, 48) := coin.object
    have first := coin.value
    have unspent := coin.unspent
    clear coin missing
    obtain ⟨headerShown, headerFixed⟩ := site.object.inputs.header.user
    obtain ⟨-, s, first', last, -, -⟩ := (site.object.frozen now.same).inputs
    have begin_ := (site.object.inputs.header.first now.same 8 (by decide)).trans start
    obtain rfl : s = b := first'.symm.trans begin_
    x_run code' 176
    refine leads_branch (fun yes => absurd yes unspent) fun _ => ?_
    x_run code' 304 139
    rw [next_index (by omega)]
    simp only [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
      (n := tx.body.inputs.val.length) (by decide) (by omega)]
    have next : (BitVec.setWidth 32 (BitVec.ofNat 64 i + 1#64)).toNat = i + 1 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [next, toNat_small (by omega)]
    have held : FirstHeld utxos tx (i + 1) := fun j small lt' => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp small with small | rfl
      · exact held j small lt'
      · rw [found]
        rfl
    refine leads_branch (fun yes => ?_) fun no => ?_
    · x_run code' 178
      rw [all_held plain (by rwa [show tx.body.inputs.val.length = i + 1 by omega])]
      exact (haveEnd (all := true) host site saved now most (by x_fact) (by x_fact) (by x_fact)
        (by x_fact; rfl)).mono fun _ => .inl
    · refine .done (.inr ⟨by omega, rfl, rfl, ?_, by x_fact, by x_fact, held, saved, F'', ?_⟩)
      · constructor <;> x_fact
      · rw [Nat.succ_mul]
        exact now

end BtcLean.Impl.ISA.X86.Chain
