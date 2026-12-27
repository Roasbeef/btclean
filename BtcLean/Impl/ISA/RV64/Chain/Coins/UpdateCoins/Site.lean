import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.SpendCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.UndoAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Rule

/-!
# The call of `UpdateCoins`

`ConnectBlock` calls the function for every transaction after the checks of its inputs. The
undo data of the transaction is an empty vector at that time. The function fills it with
the coins that the transaction spends. It does not touch it for a coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)}

/-- The room for the undo data and for one call for each input. -/
def spendRoom {missing haveCoin : Word} (V : ViewModel missing haveCoin p H) (n : Nat) : Nat :=
  units (48 * n) + n * V.cost

/-- The room for the whole transaction. -/
def updateRoom {missing haveCoin : Word} (V : ViewModel missing haveCoin p H) (tx : Tx) : Nat :=
  spendRoom V tx.body.inputs.val.length + putRoom V tx.body.outputs.val.length

/-- The ranges that `UpdateCoins` changes besides the view: its stack and the vector. -/
abbrev updateRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 65728#64, 65728), (r 12, 24)]

/-- A call of `UpdateCoins`. It uses 65728 bytes of stack. -/
structure UpdateSite (V : CoinView p H) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 65728#64, 65728)
  /-- The vector for the undo data. -/
  undo : Owned p.readable p.writable 8 (r 12, 24)
  /-- Both are in use. -/
  taken : ∀ s ∈ updateRanges r, H.Owned m s.1 s.2
  /-- Both are apart from the view. -/
  off : ∀ s ∈ updateRanges r, ∀ f ∈ F, Apart f s
  /-- They are apart from each other. -/
  gap : Apart (r 2 - 65728#64, 65728) (r 12, 24)
  /-- The vector is empty. -/
  empty : readLE m (r 12) 8 = 0#64 ∧ readLE m (r 12 + 8#64) 8 = 0#64 ∧
    readLE m (r 12 + 16#64) 8 = 0#64
  /-- The view. -/
  view : V.holds (r 11) coins F m
  /-- The transaction. -/
  object : TxAt p (r 10) tx m
  /-- The constants for the number of records. -/
  inverses : Inverses p m
  /-- The height of the block. -/
  tall : r 13 = BitVec.ofNat 64 height
  /-- It has 31 bits. -/
  high : height < 2 ^ 31
  /-- There is an input. -/
  some : 0 < tx.body.inputs.val.length
  /-- The coins of the inputs fit into one block of the allocator. -/
  many : 48 * tx.body.inputs.val.length ≤ largeLimit
  /-- The number of outputs has 31 bits. -/
  count : tx.body.outputs.val.length < 2 ^ 31
  /-- The scripts are not larger than a block. -/
  short : ∀ x ∈ tx.body.outputs.val, x.scriptPubKey.code.val.length ≤ scriptLimit
  /-- No amount is the mark of a spent coin. -/
  amounts : ∀ x ∈ tx.body.outputs.val, x.value.toBitVec ≠ spentValue
  /-- No input occurs twice. -/
  once : tx.body.spends.Nodup
  /-- Every input has a coin. -/
  found : ¬tx.Coinbase → ∀ i, ∀ lt : i < tx.body.inputs.val.length,
    ∃ coin, coins.lookup tx.body.inputs.val[i].prevout = Option.some coin
  /-- The null outpoint of a coinbase has none. -/
  none : tx.Coinbase → ∀ o ∈ tx.body.spends, coins.lookup o = Option.none
  /-- The outputs of a transaction that is not a coinbase have no older coins. -/
  fresh : ¬tx.Coinbase → ∀ i < tx.body.outputs.val.length,
    coins.lookup (madePoint tx i) = Option.none
  /-- There is room for the coins. -/
  room : ∃ k, V.room (r 11) m (k + updateRoom V tx)

/-- The vector at `a` holds the undo data of the transaction in the ranges `G`: the spent
coins, or nothing for a coinbase. -/
def UndoMade (p : Permissions) (H : Heap (Data p)) (a : Word) (tx : Tx) (coins : UtxoSet)
    (G : List (Word × Nat)) (heap : Memory) : Prop :=
  tx.Coinbase ∧ G = [] ∧ (readLE heap a 8 = 0#64 ∧ readLE heap (a + 8#64) 8 = 0#64 ∧
    readLE heap (a + 16#64) 8 = 0#64) ∨
  ¬tx.Coinbase ∧ ∃ b cs, G = undoRanges b tx.body.inputs.val.length cs ∧
    UndoHead a b tx.body.inputs.val.length cs.length heap ∧
    UndoAt p H b tx.body.inputs.val.length cs heap ∧
    tx.spentCoins? coins = some (cs.map Prod.fst)

/-- What the function does: the view stands for the set after the transaction, and the
undo data holds the spent coins. Its ranges are new or belonged to the view. -/
def UpdateBack (V : CoinView p H) (r : Nat → Word) (tx : Tx) (coins : UtxoSet) (height : Nat)
    (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64UpdateCoinsBase, r, m⟩ (F ++ updateRanges r) fun _ heap =>
    Through H (V.room (r 11)) F (updateRanges r) (updateRoom V tx) m heap ∧
      ∃ F' G, Spread H m F (F' ++ G) ∧
        V.holds (r 11) (coins.applyCore (tx.blockProvenance height) tx.body) F' heap ∧
        UndoMade p H (r 12) tx coins G heap ∧ ∀ g ∈ G, ∀ f ∈ F', Apart f g

end BtcLean.Impl.ISA.RV64.Chain
