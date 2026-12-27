import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Site

/-!
# The loop of `HaveInputs`

Checked claims:

* `all_held`: the transaction has all its coins when each input has one.
* `one_missing`: it has not when one input has none.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent : Nat} {m m₀ mid heap : Memory}

/-- The registers in front of the input `i`. -/
structure HaveRegs (cell : Word) (i : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 96#64
  /-- The size of an input record. -/
  u8 : u 8 = 104#64
  /-- The address of `HaveCoin`. -/
  u9 : u 9 = coreRV64HaveCoinBase
  /-- The constant for the number of records. -/
  u18 : u 18 = 5675921253449092805#64
  /-- The address of the guard. -/
  u19 : u 19 = cell
  /-- The mark of a spent coin. -/
  u20 : u 20 = 18446744073709551615#64
  /-- The index. -/
  u21 : u 21 = BitVec.ofNat 64 i
  /-- The transaction. -/
  u22 : u 22 = r 11
  /-- The view. -/
  u23 : u 23 = r 10
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r

/-- The first `i` inputs have coins. -/
def FirstHeld (utxos : UtxoSet) (tx : Tx) (i : Nat) : Prop :=
  ∀ j < i, ∀ lt : j < tx.body.inputs.val.length,
    (utxos.lookup tx.body.inputs.val[j].prevout).isSome

/-- All inputs of a transaction that is not a coinbase have coins. -/
theorem all_held (plain : ¬tx.Coinbase) (held : FirstHeld utxos tx tx.body.inputs.val.length) :
    (tx.inputCoins? utxos).isSome := by
  rw [Tx.inputCoins?, ite_eq_right plain, Option.isSome_iff_ne_none, Ne, Tx.spentCoins?_eq_none_iff]
  rintro ⟨input, mem, out⟩
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
  exact out (Finmap.lookup_isSome.mp (held j lt lt))

/-- One input without a coin. -/
theorem one_missing (plain : ¬tx.Coinbase) (lt : i < tx.body.inputs.val.length)
    (none : utxos.lookup tx.body.inputs.val[i].prevout = none) :
    (tx.inputCoins? utxos).isSome = false := by
  rw [Tx.inputCoins?, ite_eq_right plain, Tx.spentCoins?_eq_none_iff.mpr
    ⟨_, List.getElem_mem lt, Finmap.lookup_eq_none.mp none⟩]
  rfl

end BtcLean.Impl.ISA.RV64.Chain
