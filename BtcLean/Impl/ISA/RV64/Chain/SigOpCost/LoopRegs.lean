import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.TotalHash

/-!
# The loop of `GetTransactionSigOpCost`

Checked claims:

* `cost_all`: the numbers that the loop adds up are the cost of the Lean rule.
* `costNext`: after an input the function returns the cost, or it goes on with the
  next input.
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

/-- The registers in front of the input `i`. -/
structure LoopRegs (cell : Word) (i n : Nat) (r u : Nat → Word) : Prop where
  /-- The registers of the function. -/
  regs : TotalRegs cell n r u
  /-- The mark of a spent coin. -/
  u19 : u 19 = 18446744073709551615#64
  /-- The size of an input record. -/
  u20 : u 20 = 104#64
  /-- The constant for the number of records. -/
  u21 : u 21 = 5675921253449092805#64
  /-- The index. -/
  u24 : u 24 = BitVec.ofNat 64 i

/-- The cost in front of the input `i`. -/
def costSoFar (flags : Flags) (coins : List Coin) (tx : Tx) (i : Nat) : Nat :=
  fixedCost flags coins tx + sumFirst (inputTerm flags) coins tx i

/-- The room that the function has used in front of the input `i`. -/
def roomSoFar {missing haveCoin : Word} (V : ViewModel missing haveCoin p H) (coins : List Coin)
    (tx : Tx) (i : Nat) : Nat :=
  tx.sumOverInputs (hashRoom V) coins + sumFirst (inputRoom V) coins tx i

/-- The loop is in front of the input `i`. -/
def CostLoop (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (b : Word)
    (flags : Flags) (tx : Tx) (utxos : UtxoSet) (coins : List Coin) (F : List (Word × Nat))
    (m : Memory) (i : Nat) : State → Prop :=
  Reached (coreRV64GetTransactionSigOpCostBase + 102#64) fun u heap =>
    LoopRegs cell i (costSoFar flags coins tx i) r u ∧ u 11 = b ∧ u 14 = BitVec.ofNat 64 i ∧
    ∃ F', Viewing V lib cell r (r 2 - 65760#64, 65760) (r 11) utxos F m
      (roomSoFar V coins tx i) F' heap

/-- The whole cost of a transaction that is not a coinbase. -/
theorem cost_all (plain : ¬tx.Coinbase) :
    costSoFar flags coins tx tx.body.inputs.val.length = tx.sigOpCost flags coins := by
  rw [costSoFar, fixedCost, Tx.sigOpCost, ite_eq_right plain, ← Nat.add_assoc,
    Consensus.witnessScaleFactor, Nat.mul_comm 4, Nat.mul_comm 4]
  rfl

set_option maxRecDepth 65536 in
/-- The step to the next input. -/
theorem costNext (total : TotalSite V lib r flags tx utxos coins F m) (plain : ¬tx.Coinbase)
    (lt : i < tx.body.inputs.val.length) (start : readLE m (r 10) 8 = b)
    (loop : LoopRegs cell i (costSoFar flags coins tx i) r u)
    (u10 : u 10 = BitVec.ofNat 64 n)
    (next : costSoFar flags coins tx i + n = costSoFar flags coins tx (i + 1))
    (now : Viewing V lib cell r (r 2 - 65760#64, 65760) (r 11) utxos F m
      (roomSoFar V coins tx (i + 1)) F' heap) :
    Leads p lib ⟨coreRV64GetTransactionSigOpCostBase + 154#64, u, heap⟩ fun t =>
      TotalBack V r utxos F (totalRoom V coins tx) (tx.sigOpCost flags coins) m t ∨
      i + 1 < tx.body.inputs.val.length ∧
        CostLoop V lib cell r b flags tx utxos coins F m (i + 1) t := by
  have site := total.site
  obtain ⟨⟨u2, u8, u9, u18, u22, u25, kept⟩, u19, u20, u21, u24⟩ := loop
  have count := site.count
  obtain ⟨⟨shown, fixed⟩, s, first, last, room, rows⟩ := (site.object.frozen now.same).inputs
  have begin_ := site.object.inputs.header.first now.same 8 (by decide)
  obtain rfl : s = b := by rw [← first, begin_, start]
  have code' := now.saved.code .getTransactionSigOpCost
  rv_run code' 102 184
  rw [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
    (n := tx.body.inputs.val.length) (by decide) (by omega),
    show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
    sext_word (by omega), up_down (by omega), toNat_small (by omega), toNat_small (by omega)]
  rw [← BitVec.ofNat_add, next]
  by_cases more : i + 1 < tx.body.inputs.val.length
  · rw [ite_eq_left more]
    refine .done (.inr ⟨more, rfl, ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩,
      by rv_fact, by rv_fact, F', now⟩)
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · rw [ite_eq_right more]
    have all : tx.body.inputs.val.length = i + 1 := by omega
    refine (totalEnd site.link site.stack now (n := tx.sigOpCost flags coins) ?_ ?_).mono fun _ =>
      .inl
    · rw [roomSoFar, totalRoom, ← sumFirst_all (f := inputRoom V), all]
    · rw [← cost_all plain, all]
      constructor
      case kept => rv_keeps
      all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
