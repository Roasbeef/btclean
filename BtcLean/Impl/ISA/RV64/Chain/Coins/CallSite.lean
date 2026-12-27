import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinView
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt

/-!
# The arguments of a call for one coin

The functions of `CCoinsViewCache` that ask for one coin get the view at A0 and the
outpoint at A1. Their callers give them 64 KiB of stack, because a coin that is not
in the cache comes from the view below.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A call for the coin of the outpoint `o`. -/
structure CoinSite {p : Permissions} {H : Heap (Data p)} (V : CoinView p H) (r : Nat → Word)
    (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 65536#64, 65536)
  /-- The stack is in use. -/
  taken : H.Owned m (r 2 - 65536#64) 65536
  /-- The stack is apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 2 - 65536#64, 65536)
  /-- The view. -/
  view : V.holds (r 10) coins F m
  /-- The outpoint. -/
  point : OutPointAt p (r 11) o m
  /-- The call does not change the outpoint. -/
  still : Fixed p.writable (r 11, 36) ∨ H.Owned m (r 11) 36 ∧
    ∀ q ∈ F ++ [(r 2 - 65536#64, 65536)], Apart q (r 11, 36)
  /-- There is room for one coin. -/
  room : ∃ k, H.room m (k + V.cost)

end BtcLean.Impl.ISA.RV64.Chain
