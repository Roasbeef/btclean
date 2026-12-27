import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Regs
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Values

/-!
# The loop of `CheckTxInputs`

The registers and the memory in front of an input, and after the last one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

/-- The registers in the loop. -/
structure FeeLoopRegs (i total : Nat) (r u : Nat → Word) : Prop where
  /-- The registers with the arguments. -/
  regs : FeeRegs r u
  /-- The transaction. -/
  u25 : u 25 = r 10
  /-- The maximum amount. -/
  u9 : u 9 = BitVec.ofNat 64 Consensus.maxMoney
  /-- The index. -/
  u18 : u 18 = BitVec.ofNat 64 i
  /-- The mark of a spent coin. -/
  u20 : u 20 = 18446744073709551615#64
  /-- The size of an input record. -/
  u21 : u 21 = 104#64
  /-- The constant for the number of records. -/
  u22 : u 22 = 5675921253449092805#64
  /-- The mask for a height. -/
  u24 : u 24 = 2147483647#64
  /-- One less than the depth of a coinbase that can be spent. -/
  u26 : u 26 = 99#64
  /-- The amounts so far. -/
  u27 : u 27 = BitVec.ofNat 64 total

/-- The loop is in front of the input `i`. -/
def FeeLoop (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (b : Word)
    (tx : Tx) (utxos : UtxoSet) (height : Nat) (F : List (Word × Nat)) (m : Memory) (i : Nat) :
    State → Prop :=
  Reached (coreRV64CheckTxInputsBase + 186#64) fun u heap =>
    FeeLoopRegs i (firstValue utxos tx i) r u ∧ u 11 = b ∧ u 14 = BitVec.ofNat 64 i ∧
    firstValue utxos tx i ≤ Consensus.maxMoney ∧ FirstMature utxos tx height i ∧
    FeeSaved p lib cell r heap ∧ Flagged r 1#64 heap ∧
    ∃ F', Watching V (r 2 - 66384#64, 66384) (r 12) utxos F m
      (tx.body.inputs.val.length * V.cost + i * V.cost) F' heap

/-- The state after the loop. -/
def FeeSummed (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (tx : Tx) (utxos : UtxoSet) (height : Nat) (F : List (Word × Nat)) (m : Memory) :
    State → Prop :=
  FeeAt V lib cell r utxos F m 1196#64 (2 * (tx.body.inputs.val.length * V.cost)) fun u _ heap =>
    Flagged r 1#64 heap ∧ u 25 = r 10 ∧
      u 27 = BitVec.ofNat 64 (firstValue utxos tx tx.body.inputs.val.length) ∧
      firstValue utxos tx tx.body.inputs.val.length ≤ Consensus.maxMoney ∧
      FirstMature utxos tx height tx.body.inputs.val.length

end BtcLean.Impl.ISA.RV64.Chain
