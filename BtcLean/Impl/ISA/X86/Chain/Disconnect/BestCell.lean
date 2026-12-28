import BtcLean.Impl.ISA.X86.Chain.Coins.SpendCoin

/-!
# The best block of a coin view on x86-64

A coin view keeps the hash of the block whose coins it has at offset 17 of its object.

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The coin views `V` keep the hash of their best block at offset 17, and their coins do not
depend on it. -/
structure BestCell {p : Permissions} {H : Heap (UserData p)} (V : CoinView p H) : Prop where
  /-- The program may write the hash. -/
  own : ∀ {v coins F m}, V.holds v coins F m → Owned (reads p) (writes p) 1 (v + 17#64, 32)
  /-- It lies in a range of the view. -/
  inside : ∀ {v coins F m}, V.holds v coins F m → ∃ f ∈ F, Part (v + 17#64, 32) f
  /-- The view keeps its coins if only the hash changes. -/
  stamp : ∀ {v coins F m heap}, V.holds v coins F m → Changes [(v + 17#64, 32)] m heap →
    V.holds v coins F heap
  /-- It also keeps its room. -/
  room : ∀ {v coins F m heap}, V.holds v coins F m → Changes [(v + 17#64, 32)] m heap →
    ∀ k, V.room v m k → V.room v heap k

end BtcLean.Impl.ISA.X86.Chain
