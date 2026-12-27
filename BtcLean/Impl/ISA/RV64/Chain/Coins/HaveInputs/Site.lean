import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinView
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# A call of `HaveInputs`

The caller gives a view and a transaction. The function returns a truth value. The
view may have other ranges afterwards, but it stands for the same set of coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent : Nat} {m m₀ mid heap : Memory}

/-- A call of `HaveInputs`. It uses 65600 bytes of stack. -/
structure HaveSite (V : CoinView p H) (r : Nat → Word) (tx : Tx) (utxos : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 65600#64, 65600)
  /-- The stack is in use. -/
  taken : H.Owned m (r 2 - 65600#64) 65600
  /-- The stack is apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 2 - 65600#64, 65600)
  /-- The transaction. -/
  object : TxAt p (r 11) tx m
  /-- The constants for the number of records. -/
  inverses : Inverses p m
  /-- The view. -/
  view : V.holds (r 10) utxos F m
  /-- The number of inputs has 31 bits. -/
  count : tx.body.inputs.val.length < 2 ^ 31
  /-- There is room for the coins. -/
  room : ∃ k, V.room (r 10) m (k + tx.body.inputs.val.length * V.cost)

/-- What the function returns: one if every input has a coin. -/
def HaveBack (V : CoinView p H) (r : Nat → Word) (utxos : UtxoSet) (F : List (Word × Nat))
    (cost : Nat) (all : Bool) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64HaveInputsBase, r, m⟩ (F ++ [(r 2 - 65600#64, 65600)]) fun q heap =>
    q 10 = (if all then 1#64 else 0#64) ∧ Through H (V.room (r 10)) F
      [(r 2 - 65600#64, 65600)] cost m heap ∧ ∃ F', Spread H m F F' ∧ V.holds (r 10) utxos F' heap

end BtcLean.Impl.ISA.RV64.Chain
