import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.CallSite

/-!
# A call of `AddCoins` on x86-64

The caller is `UpdateCoins`, with the flag `check` set to false. So the function takes
every outpoint of a coinbase as one that may exist, and every other outpoint as new.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spread Through TxAt madePoint putFirst putRoom scriptLimit
  spentValue)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- A call of `AddCoins` with the view at RDI, the transaction at RSI, the height in EDX and
the flag `check` in CL. It uses 4760 bytes of stack. -/
structure PutSite (V : CoinView p H) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4760#64, 4760)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - 4760#64) 4768
  /-- They are apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 4 - 4760#64, 4768)
  /-- The view. -/
  view : V.holds (r 7) coins F m
  /-- The transaction. -/
  object : TxAt (user p) (r 6) tx m
  /-- The height of the block. -/
  tall : ((r 2).setWidth 32).setWidth 64 = BitVec.ofNat 64 height
  /-- It has 31 bits. -/
  high : height < 2 ^ 31
  /-- The function does not check for older coins. -/
  unchecked : (r 1).setWidth 8 = 0#8
  /-- The number of outputs has 31 bits. -/
  count : tx.body.outputs.val.length < 2 ^ 31
  /-- The scripts are not larger than a block. -/
  short : ∀ x ∈ tx.body.outputs.val, x.scriptPubKey.code.val.length ≤ scriptLimit
  /-- No amount is the mark of a spent coin. -/
  amounts : ∀ x ∈ tx.body.outputs.val, x.value.toBitVec ≠ spentValue
  /-- The outputs of a transaction that is not a coinbase have no older coins. -/
  fresh : ¬tx.Coinbase → ∀ i < tx.body.outputs.val.length, coins.lookup (madePoint tx i) = none
  /-- There is room for the coins. -/
  room : ∃ k, V.room (r 7) m (k + putRoom V tx.body.outputs.val.length)

/-- What the function does: the view stands for the set with the coins of all outputs. -/
def PutBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (tx : Tx)
    (coins : UtxoSet) (height : Nat) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64AddCoinsBase, r, f, m, fs⟩ (F ++ [(r 4 - 4760#64, 4760)]) fun _ heap =>
    Through H (V.room (r 7)) F [(r 4 - 4760#64, 4760)]
      (putRoom V tx.body.outputs.val.length) m heap ∧ ∃ F', Spread H m F F' ∧
        V.holds (r 7) (putFirst coins tx height tx.body.outputs.val.length) F' heap

end BtcLean.Impl.ISA.X86.Chain
