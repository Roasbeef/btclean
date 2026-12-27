import BtcLean.Impl.ISA.RV64.Chain.InputSigOps
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.LoopRegs

/-!
# One input in `GetTransactionSigOpCost`

The function looks up the coin of the input and adds the witness count of the
input.

Checked claims:

* `costRound`: the loop returns the cost, or it goes on with the next input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory} {flags : Flags}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem costRound (cover : lib.Covers (heapLibrary H)) (access : AccessesCoins V lib m)
    (total : TotalSite V lib r flags tx utxos coins F m) (plain : ¬tx.Coinbase)
    (lt : i < tx.body.inputs.val.length) (start : readLE m (r 10) 8 = b) {t : State}
    (now : CostLoop V lib cell r b flags tx utxos coins F m i t) :
    Leads p lib t fun t =>
      TotalBack V r utxos F (totalRoom V coins tx) (tx.sigOpCost flags coins) m t ∨
      i + 1 < tx.body.inputs.val.length ∧
        CostLoop V lib cell r b flags tx utxos coins F m (i + 1) t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, loop, u11, u14, F', now⟩ := now
  dsimp only at at_ loop u11 u14 now
  subst at_
  have site := total.site
  obtain ⟨coin, coinAt, lookup⟩ := found_coin site.found plain lt
  have stack := site.stack
  have few := sumFirst_room (f := inputRoom V) lt coinAt
  have rows : Rows p (InputAt p) 104 b tx.body.inputs.val heap := by
    obtain ⟨-, s, first, -, -, rows⟩ := (site.object.frozen now.same).inputs
    have begin_ := site.object.inputs.header.first now.same 8 (by decide)
    rwa [show s = b by rw [← first, begin_, start]] at rows
  have row := rows.at lt
  obtain ⟨⟨u2, u8, u9, u18, u22, u25, kept⟩, u19, u20, u21, u24⟩ := id loop
  have code' := now.saved.code .getTransactionSigOpCost
  rv_run code'
  rw [BitVec.mul_comm, ← BitVec.ofNat_mul]
  have fixed := row.record.fixed
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id now.saved.host
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64GetTransactionSigOpCostBase + 118#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 112#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 11 := by subst regs'; rv_fact
  have w11 : w 11 = b + BitVec.ofNat 64 (104 * i) := by subst regs'; rv_fact
  have w23 : w 23 = BitVec.ofNat 64 (104 * i) := by subst regs'; rv_fact
  have wregs : LoopRegs cell i (costSoFar flags coins tx i) r w := by
    subst regs'
    refine ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
    constructor <;> rv_fact
  clear regs' u11 u14
  have below : w 2 - 65536#64 = r 2 - 65648#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 65648#64, 65536) (r 2 - 65760#64, 65760) := by region
  refine leads_access access now.same (now.site (o := tx.body.inputs.val[i].prevout)
    (stack := by rw [below]; region) (part := by rw [below]; exact low)
    (link := by rw [w1]; decide) (w10 := w10) (point := by rw [w11]; exact row.point)
    (fixed := by rw [w11]; exact fun x hit => fixed x (Part.head (by decide) x hit)) total.room (by
      have : V.cost ≤ inputRoom V tx.body.inputs.val[i].scriptSig.code.val coin
        (tx.inputWitness i) := Nat.le_add_right _ _
      unfold roomSoFar totalRoom
      omega)) keep ?_
  intro q out F'' q2 kept' still step grown view shown'
  rw [w1]
  rw [below, w10] at step
  rw [lookup] at shown'
  replace now := now.access step still grown (w10 ▸ view) (by simpa using ⟨low, by region⟩)
  obtain ⟨⟨g, inside, part'⟩, s, held, f, mem, part⟩ := id shown'
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at held part'
  have loop : LoopRegs cell i (costSoFar flags coins tx i) r q := by
    obtain ⟨⟨w2, w8, w9, w18, w22, w25, kept⟩, w19, w20, w21, w24⟩ := wregs
    refine ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
    constructor
    case kept => exact fun k mem => (kept' k (by revert k; decide)).trans (kept k mem)
    all_goals rv_fact
  have q23 : q 23 = BitVec.ofNat 64 (104 * i) := by rv_fact
  clear kept' wregs w23 w10 w11 w1 q2 grown view step shown' rows
  have row := row.frozen still
  have begin_ := (site.object.inputs.header.first now.same 8 (by decide)).trans start
  have headerAt := site.object.inputs.header.shown
  have headerFixed := site.object.inputs.header.fixed
  clear still
  have object := held.object
  have value := held.value
  have field : Part (a + 8#64, 32) (a, 48) := by region
  have away {x : Word} {k : Nat} (low : Part (x, k) (r 2 - 65760#64, 65760)) :
      Apart (x, k) (a + 8#64, 32) ∧
        Apart (x, k) (s, coin.output.scriptPubKey.code.val.length) :=
    ⟨((now.away g inside).mono_right low).symm.mono_right (field.trans part'), ((now.away f
      mem).mono_right low).symm.mono_right part⟩
  obtain ⟨⟨u2, u8, u9, u18, u22, u25, kept⟩, u19, u20, u21, u24⟩ := id loop
  have code' := now.saved.code .getTransactionSigOpCost
  rv_run code'
  refine leads_branch (fun yes => absurd yes held.unspent) fun _ => ?_
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64GetTransactionSigOpCostBase + 154#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 112#64 := by subst regs'; rv_fact
  have w10 : w 10 = b + BitVec.ofNat 64 (104 * i) + 40#64 := by subst regs'; rv_fact
  have w11 : w 11 = a + 8#64 := by subst regs'; rv_fact
  have w12 : w 12 = b + 80#64 + BitVec.ofNat 64 (104 * i) := by
    subst regs'
    rv_fact
    exact congrArg _ (BitVec.add_comm ..)
  have w13 : w 13 = r 12 := by subst regs'; rv_fact
  have wloop : LoopRegs cell i (costSoFar flags coins tx i) r w := by
    subst regs'
    refine ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  clear regs' code'
  have below : w 2 - 4416#64 = r 2 - 4528#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 4528#64, 4416) (r 2 - 65760#64, 65760) := by region
  have room := sumFirst_next (f := inputRoom V) lt coinAt
  have cost := sumFirst_next (f := inputTerm flags) lt coinAt
  have unit : inputRoom V tx.body.inputs.val[i].scriptSig.code.val coin (tx.inputWitness i) =
    V.cost + inputCost coin.output.scriptPubKey.code.val tx.body.inputs.val[i].scriptSig.code.val
      (tx.inputWitness i) := rfl
  have limit : inputTerm flags tx.body.inputs.val[i].scriptSig.code.val coin (tx.inputWitness i) <
      2 ^ 32 :=
    ((Nat.le_add_left _ _).trans (sumFirst_room (f := inputTerm flags) lt coinAt)).trans_lt
      (show _ < 2 ^ 32 from total.witness)
  have lt' : i < (witnessStacks tx).length := by
    rw [witnessStacks, List.length_map, List.length_range]
    exact lt
  have stackAt := (site.object.frozen now.same).witness.at lt'
  rw [begin_] at stackAt
  have itemSmall := total.items _ (List.getElem_mem lt')
  rw [show (witnessStacks tx)[i] = tx.inputWitness i by simp [witnessStacks]] at stackAt itemSmall
  refine leads_handed (leads_countWitnessSigOps (flags := flags)
    (lock := coin.output.scriptPubKey.code.val)
    (sig := tx.body.inputs.val[i].scriptSig.code.val) (witness := tx.inputWitness i)
    now.saved.host now.saved.code now.saved.callees cover
    ⟨by rw [w1]; decide, by rw [below]; region, by rw [below]; exact taken_part now.mine low,
      by rw [w10]; exact row.script, site.small _ (List.getElem_mem lt),
      by rw [w11]; exact held.script, by rw [below, w11]; exact (away low).1,
      by rw [below]; exact (away low).2, by rw [w12]; exact stackAt, itemSmall,
      w13.trans total.mask, total.both, total.built.frozen now.same,
      (now.room total.room (by unfold roomSoFar totalRoom; omega)).imp fun _ => V.room_heap⟩) keep
      ?_
  rintro x fin x2 kept' - ⟨step, x10⟩ still
  rw [below] at step
  rw [w1]
  replace x10 := x10.trans (congrArg _ (Nat.mod_eq_of_lt limit))
  replace now := now.beside step still (by simpa using ⟨low, by region⟩)
  refine costNext total plain lt start (n := inputTerm flags _ coin _) ?_ x10 ?_
    (now.less (k := roomSoFar V coins tx (i + 1)) (by unfold roomSoFar; omega))
  · obtain ⟨⟨w2, w8, w9, w18, w22, w25, kept⟩, w19, w20, w21, w24⟩ := wloop
    refine ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
    constructor
    case kept => exact fun k mem => (kept' k (by revert k; decide)).trans (kept k mem)
    all_goals rv_fact
  · rw [costSoFar, costSoFar, cost, Nat.add_assoc]

end BtcLean.Impl.ISA.RV64.Chain
