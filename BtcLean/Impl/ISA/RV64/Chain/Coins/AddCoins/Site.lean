import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Rule
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt

/-!
# The call of `AddCoins`

`UpdateCoins` calls `AddCoins` with the flag `check` set to false. The function then takes
every outpoint of a coinbase as one that may exist, and every other outpoint as new. The
rule about duplicate transactions gives the second.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)}

/-- The largest size of a script in a block. -/
abbrev scriptLimit : Nat := 4000000

/-- The room for the coins of `n` outputs: a call for each coin and a block for its script. -/
def putRoom {missing haveCoin : Word} (V : ViewModel missing haveCoin p H) (n : Nat) : Nat :=
  n * (V.cost + units scriptLimit)

/-- A call of `AddCoins`. It uses 16688 bytes of stack. -/
structure PutSite (V : CoinView p H) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 16688#64, 16688)
  /-- The stack is in use. -/
  taken : H.Owned m (r 2 - 16688#64) 16688
  /-- The stack is apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 2 - 16688#64, 16688)
  /-- The view. -/
  view : V.holds (r 10) coins F m
  /-- The transaction. -/
  object : TxAt p (r 11) tx m
  /-- The constants for the number of records. -/
  inverses : Inverses p m
  /-- The height of the block. -/
  tall : r 12 = BitVec.ofNat 64 height
  /-- It has 31 bits. -/
  high : height < 2 ^ 31
  /-- The function does not check for older coins. -/
  unchecked : r 13 = 0#64
  /-- The number of outputs has 31 bits. -/
  count : tx.body.outputs.val.length < 2 ^ 31
  /-- The scripts are not larger than a block. -/
  short : ∀ x ∈ tx.body.outputs.val, x.scriptPubKey.code.val.length ≤ scriptLimit
  /-- No amount is the mark of a spent coin. -/
  amounts : ∀ x ∈ tx.body.outputs.val, x.value.toBitVec ≠ spentValue
  /-- The outputs of a transaction that is not a coinbase have no older coins. -/
  fresh : ¬tx.Coinbase → ∀ i < tx.body.outputs.val.length, coins.lookup (madePoint tx i) = none
  /-- There is room for the coins. -/
  room : ∃ k, V.room (r 10) m (k + putRoom V tx.body.outputs.val.length)

/-- What the function does: the view stands for the set with the coins of all outputs. -/
def PutBack (V : CoinView p H) (r : Nat → Word) (tx : Tx) (coins : UtxoSet) (height : Nat)
    (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64AddCoinsBase, r, m⟩ (F ++ [(r 2 - 16688#64, 16688)]) fun _ heap =>
    Through H (V.room (r 10)) F [(r 2 - 16688#64, 16688)]
      (putRoom V tx.body.outputs.val.length) m heap ∧ ∃ F', Spread H m F F' ∧
        V.holds (r 10) (putFirst coins tx height tx.body.outputs.val.length) F' heap

end BtcLean.Impl.ISA.RV64.Chain
