import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Pay
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.RefusedState

/-!
# `CheckTxInputs` with its state object

`leads_checkTxInputs` ends in front of the code that builds the reason of a rejection. This module
says what the whole function does, so that `ConnectBlock` can use it as a function that returns.

Checked claims:

* `ChecksInputs.frozen`: the function keeps its behavior from any later memory on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m₀ m : Memory}

/-- A call of `CheckTxInputs` with an empty state object at A1. -/
structure CheckSite (V : CoinView p H) (r : Nat → Word) (tx : Tx) (utxos : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The other arguments. -/
  site : FeeSite V r tx utxos height F m
  /-- The object. -/
  state : EmptyState p H (r 11) m
  /-- It is apart from the view. -/
  stateOff : ∀ f ∈ F, Apart f (r 11, 72)
  /-- It is apart from the stack. -/
  stateGap : Apart (r 2 - 66384#64, 66384) (r 11, 72)
  /-- It is apart from the fee. -/
  feeApart : Apart (r 14, 8) (r 11, 72)

/-- The room for the coins of the inputs and for the texts of a rejection. -/
def checkRoom (V : CoinView p H) (tx : Tx) : Nat :=
  2 * (tx.body.inputs.val.length * V.cost) + refuseRoom

/-- The parts of the memory that the function may change apart from the view: its stack, the fee and
the state object. -/
abbrev checkRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 66384#64, 66384), (r 14, 8), (r 11, 72)]

/-- What the function returns. It is true with the fee, or false with the reason. -/
def CheckBack (V : CoinView p H) (r : Nat → Word) (tx : Tx) (utxos : UtxoSet) (height : Nat)
    (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64CheckTxInputsBase, r, m⟩ (F ++ checkRanges r) fun q heap =>
    Through H (V.room (r 12)) F (checkRanges r) (checkRoom V tx) m heap ∧
      ∃ F', Spread H m F F' ∧ V.holds (r 12) utxos F' heap ∧
        (q 10 = 1#64 ∧ tx.InputsValid utxos height ∧ EmptyState p H (r 11) heap ∧
            readLE heap (r 14) 8 = BitVec.ofNat 64
              (firstValue utxos tx tx.body.inputs.val.length - tx.valueOut) ∨
          q 10 = 0#64 ∧ ¬tx.InputsValid utxos height ∧ RefusedState p H (r 11) F' m heap)

/-- From the memory `m₀` on, the machine code of `CheckTxInputs` decides the Lean rule. -/
def ChecksInputs (V : CoinView p H) (lib : Library) (m₀ : Memory) : Prop :=
  ∀ {r tx utxos height F m}, Frozen p m₀ m → CheckSite V r tx utxos height F m →
    Leads p lib ⟨coreRV64CheckTxInputsBase, r, m⟩ (CheckBack V r tx utxos height F m)

/-- It does so from any later memory on. -/
theorem ChecksInputs.frozen {V : CoinView p H} (h : ChecksInputs V lib m₀)
    (same : Frozen p m₀ m) : ChecksInputs V lib m := fun later => h (same.trans later)

end BtcLean.Impl.ISA.RV64.Chain
