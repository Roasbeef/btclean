import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Next
import BtcLean.Impl.ISA.X86.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.CoinWord
import BtcLean.Impl.ISA.X86.Chain.Coins.WatchSite

/-!
# One input in `CheckTxInputs` on x86-64

Checked claims:

* `feeRound`: the function rejects the transaction, leaves the loop, or goes on with the next
  input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (InputAt Since Watching changes_frozen each_found firstValue
  taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs b : Word}
  {r : Nat → Word} {f : Flags} {tx : Tx} {utxos : UtxoSet} {F : List (Word × Nat)}
  {i height : Nat} {m : Memory}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem feeRound (host : Host p lib fs) (access : AccessesCoins V lib fs m)
    (site : FeeSite V r tx utxos height F m) (all : (tx.inputCoins? utxos).isSome)
    (lt : i < tx.body.inputs.val.length) (start : readLE m (r 7) 8 = b) {t : State}
    (now : FeeLoop V fs r b tx utxos height F m i t) :
    Leads p lib t fun t => (∃ fault, FeeRefused V fs r tx utxos height F m fault t) ∨
      FeeSummed V fs r tx utxos height F m t ∨
      i + 1 < tx.body.inputs.val.length ∧ FeeLoop V fs r b tx utxos height F m (i + 1) t := by
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, loop, u7, u6, low, mature, saved, data, F', now⟩ := now
  dsimp only at at_ tls loop u7 u6 saved data now
  subst at_
  obtain rfl := tls.symm
  have stack := site.stack
  have count := site.count
  have record {out : Memory} (same : Frozen (user p) m out) :
      InputAt (user p) (b + BitVec.ofNat 64 (104 * i)) tx.body.inputs.val[i] out := by
    obtain ⟨-, s, first, -, -, rows⟩ := site.object.inputs
    obtain rfl : s = b := first.symm.trans start
    exact (rows.at lt).frozen same
  have ⟨⟨u4, u12, df⟩, u3, u5, u13, u14, u15⟩ := loop
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := saved.code .checkTxInputs
  x_run code'
  rw [record_offset]
  have place : Part (r 4 - 768#64, 8) (r 4 - 66344#64, 66344) := by region
  obtain ⟨state, flag⟩ := data
  refine leads_pause (known := fun mid => Changes [(r 4 - 768#64, 8)] heap mid ∧
    readLE mid (r 4 - 768#64) 8 = 4646349#64) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, ret⟩
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have step := Since.changes (H := H) stores (by simpa using taken_part now.mine place)
  have frame : Copy heap mid (r 4 - 760#64) (r 4 - 760#64) 768 := step.copy (taken_part
    (now.step.owned site.taken site.off) (by region)) (by simpa using by region)
  replace saved := saved.copied host still frame
  replace now := now.beside step still (by simpa using place)
  have data : FeeLocal r mid := ⟨by x_fact, by x_fact⟩
  clear stores still step frame code' state flag place
  have row := record now.same
  have most : (i + 1) * V.cost ≤ tx.body.inputs.val.length * V.cost := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at most
  have below : r 4 - 768#64 - 65544#64 = r 4 - 66312#64 := by rw [BitVec.sub_sub]; rfl
  have top : r 4 + 18446744073709550848#64 = r 4 - 768#64 := by bv_omega
  refine leads_access (o := tx.body.inputs.val[i].prevout) access now.same (watch_site
    (total := 2 * (tx.body.inputs.val.length * V.cost)) now
    (by simp only [↓readPut]; rw [top, below]; region)
    (by simp only [↓readPut]; rw [top, below]; region) ?_ (by x_fact) ?_ (by x_fact) ?_ ?_
      site.room (by omega)) keep ?_
  all_goals simp only [↓readPut]
  · rw [top, ret]
    x_side
  · rw [top]
    region
  · exact row.point
  · exact fun x hit => row.record.fixed x (Part.head (by decide) x hit)
  rw [top, below]
  intro q g out F'' q4 kept df still step grown view shown
  rw [ret]
  have inside : Part (r 4 - 66312#64, 65544) (r 4 - 66344#64, 66344) := by region
  have copy := FeeSaved.copy site now step (by simpa using by region)
  replace saved := saved.copied host still copy
  replace now := (now.access step still grown view (by simpa using inside)).less
    (k := tx.body.inputs.val.length * V.cost + (i + 1) * V.cost) (by rw [Nat.succ_mul]; omega)
  obtain ⟨state, flag⟩ := data
  have data : FeeLocal r out := ⟨by x_fact, by x_fact⟩
  have loop : FeeLoopRegs i (firstValue utxos tx i) height r q := by
    refine ⟨?_, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
    constructor <;> x_fact
  clear kept ret row step still copy grown view inside state flag u3 u4 u5 u6 u7 u12 u13 u14 u15
  obtain ⟨coin, found⟩ : ∃ coin, utxos.lookup tx.body.inputs.val[i].prevout = some coin :=
    each_found all site.plain lt
  rw [found] at shown
  obtain ⟨-, s, coinAt, -⟩ := shown
  generalize q0 : q 0 = a at coinAt
  have object : Shown (reads p) 8 (a, 48) := coinAt.object
  have value := coinAt.value
  have origin := coinAt.origin
  have ⟨⟨u4, u12, _⟩, u3, u5, u13, u14, u15⟩ := loop
  obtain ⟨state, flag⟩ := id data
  have code' := saved.code .checkTxInputs
  x_run code'
  refine leads_branch (fun yes => absurd yes coinAt.unspent) fun _ => ?_
  x_run code' 243
  rw [coin_flag origin]
  have onward (x : Nat → Word) (g : Flags) (x6 : x 6 = coin.output.value.toBitVec)
      (loop : FeeLoopRegs i (firstValue utxos tx i) height r x) (ok : coin.Mature height) :=
    feeNext (lib := lib) (g := g) site lt start found loop x6 low
      (mature.next found ok) saved data now
  by_cases mined : coin.provenance.coinbase = true
  · rw [ite_eq_left mined]
    refine leads_branch (fun no => absurd no (by decide)) fun _ => ?_
    x_run code' 243
    rw [coin_depth site.high coinAt.high]
    refine leads_branch (fun young => ?_) fun ok => ?_
    · refine .done (.inl ⟨.immature, ⟨rfl, rfl, ?_, saved, F'', data.1, now.less (by
        rw [Nat.succ_mul]
        omega)⟩, fun every => ?_⟩)
      · constructor <;> x_fact
      · have := every i lt lt coin found mined
        rw [Consensus.coinbaseMaturity] at this
        omega
    · refine onward _ _ (by x_fact) ?_ fun _ => ?_
      · refine ⟨?_, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
        constructor <;> x_fact
      · rw [Consensus.coinbaseMaturity]
        omega
  · rw [ite_eq_right mined]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    refine onward _ _ (by x_fact) ?_ (fun yes => absurd yes mined)
    refine ⟨?_, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
    constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
