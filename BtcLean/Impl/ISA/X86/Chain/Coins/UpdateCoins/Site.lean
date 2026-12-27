import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Site

/-!
# The call of `UpdateCoins` on x86-64

`ConnectBlock` calls the function for every transaction after the checks of its inputs. The
undo data of the transaction is an empty vector at that time. The function fills it with
the coins that the transaction spends. It does not touch it for a coinbase.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spread Through TxAt UndoMade madePoint scriptLimit spentValue
  updateRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- The ranges that `UpdateCoins` changes besides the view: its stack with the return address,
and the vector for the undo data. -/
abbrev updateRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 65704#64, 65712), (r 2, 24)]

/-- A call of `UpdateCoins` with the transaction at RDI, the view at RSI, the vector for the
undo data at RDX and the height in ECX. It uses 65704 bytes of stack. -/
structure UpdateSite (V : CoinView p H) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 65704#64, 65704)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The vector for the undo data. -/
  undo : Owned (reads p) (writes p) 8 (r 2, 24)
  /-- Both are in use. -/
  taken : ∀ s ∈ updateRanges r, H.Owned m s.1 s.2
  /-- Both are apart from the view. -/
  off : ∀ s ∈ updateRanges r, ∀ f ∈ F, Apart f s
  /-- They are apart from each other. -/
  gap : Apart (r 4 - 65704#64, 65712) (r 2, 24)
  /-- The vector is empty. -/
  empty : readLE m (r 2) 8 = 0#64 ∧ readLE m (r 2 + 8#64) 8 = 0#64 ∧
    readLE m (r 2 + 16#64) 8 = 0#64
  /-- The view. -/
  view : V.holds (r 6) coins F m
  /-- The transaction. -/
  object : TxAt (user p) (r 7) tx m
  /-- The height of the block. -/
  tall : ((r 1).setWidth 32).setWidth 64 = BitVec.ofNat 64 height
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
  room : ∃ k, V.room (r 6) m (k + updateRoom V tx)

/-- What the function does: the view stands for the set after the transaction, and the
undo data holds the spent coins. Its ranges are new or belonged to the view. -/
def UpdateBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (tx : Tx)
    (coins : UtxoSet) (height : Nat) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64UpdateCoinsBase, r, f, m, fs⟩ (F ++ updateRanges r) fun _ heap =>
    Through H (V.room (r 6)) F (updateRanges r) (updateRoom V tx) m heap ∧
      ∃ F' G, Spread H m F (F' ++ G) ∧
        V.holds (r 6) (coins.applyCore (tx.blockProvenance height) tx.body) F' heap ∧
        UndoMade (user p) H (r 2) tx coins G heap ∧ ∀ g ∈ G, ∀ f ∈ F', Apart f g

end BtcLean.Impl.ISA.X86.Chain
