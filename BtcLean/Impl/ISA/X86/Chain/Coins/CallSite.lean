import BtcLean.Impl.ISA.BlockImages.CoreCoinsAMD64
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.ViewModel
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The arguments of a call for one coin on x86-64

The functions of `CCoinsViewCache` that ask for one coin get the view at RDI and
the outpoint at RSI. Their callers give them about 64 KiB of stack, because a coin
that is not in the cache comes from the view below.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (OutPointAt ViewModel)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The static coin object that stands for a missing coin. -/
abbrev emptyCoinAddress : Word := 16574592#64

/-- A coin view of the x86-64 program. -/
abbrev CoinView (p : Permissions) (H : Heap (UserData p)) :=
  ViewModel emptyCoinAddress coreAMD64HaveCoinBase (user p) H

/-- A call for the coin of the outpoint `o` with `n` bytes of stack. -/
structure CoinSite {p : Permissions} {H : Heap (UserData p)} (V : CoinView p H) (n : Nat)
    (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint)
    (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - BitVec.ofNat 64 n, n)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - BitVec.ofNat 64 n) (n + 8)
  /-- They are apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 4 - BitVec.ofNat 64 n, n + 8)
  /-- The view. -/
  view : V.holds (r 7) coins F m
  /-- The outpoint. -/
  point : OutPointAt (user p) (r 6) o m
  /-- The call does not change the outpoint. -/
  still : Fixed (user p).writable (r 6, 36) ∨ H.Owned m (r 6) 36 ∧
    ∀ q ∈ F ++ [(r 4 - BitVec.ofNat 64 n, n + 8)], Apart q (r 6, 36)
  /-- There is room for one coin. -/
  room : ∃ k, V.room (r 7) m (k + V.cost)

end BtcLean.Impl.ISA.X86.Chain
