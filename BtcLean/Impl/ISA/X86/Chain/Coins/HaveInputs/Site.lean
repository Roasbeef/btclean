import BtcLean.Impl.ISA.RV64.Chain.Coins.Through
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.X86.Chain.Coins.CallSite

/-!
# A call of `HaveInputs` on x86-64

The caller gives a view and a transaction. The function returns a truth value. The
view may have other ranges afterwards, but it stands for the same set of coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spread Through TxAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- A call of `HaveInputs`. It uses 65576 bytes of stack. -/
structure HaveSite (V : CoinView p H) (r : Nat → Word) (tx : Tx) (utxos : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 65576#64, 65576)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - 65576#64) 65584
  /-- They are apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 4 - 65576#64, 65584)
  /-- The transaction. -/
  object : TxAt (user p) (r 6) tx m
  /-- The view. -/
  view : V.holds (r 7) utxos F m
  /-- The number of inputs has 31 bits. -/
  count : tx.body.inputs.val.length < 2 ^ 31
  /-- There is room for the coins. -/
  room : ∃ k, V.room (r 7) m (k + tx.body.inputs.val.length * V.cost)

/-- What the function returns: one if every input has a coin. -/
def HaveBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (utxos : UtxoSet)
    (F : List (Word × Nat)) (cost : Nat) (all : Bool) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64HaveInputsBase, r, f, m, fs⟩ (F ++ [(r 4 - 65576#64, 65576)]) fun q heap =>
    q 0 = (if all then 1#64 else 0#64) ∧ Through H (V.room (r 7)) F
      [(r 4 - 65576#64, 65576)] cost m heap ∧ ∃ F', Spread H m F F' ∧ V.holds (r 7) utxos F' heap

end BtcLean.Impl.ISA.X86.Chain
