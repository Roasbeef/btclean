import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.X86.Chain.Coins.CallSite

/-!
# A call for one coin from a function that watches a view on x86-64

Checked claims:

* `watch_site`: the arguments of a call for one coin. The call and its return address
  are in the stack of the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (OutPointAt Watching taken_part)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {V : CoinView p H} {v : Word} {w : Nat → Word}
  {coins : UtxoSet} {S : Word × Nat} {F F' : List (Word × Nat)} {spent n total : Nat}
  {m heap : Memory} {o : OutPoint}

/-- The arguments of a call for one coin. -/
theorem watch_site (h : Watching V S v coins F m spent F' heap)
    (stack : Owned (reads p) (writes p) 16 (w 4 - BitVec.ofNat 64 n, n))
    (part : Part (w 4 - BitVec.ofNat 64 n, n + 8) S) (link : Canonical (readLE heap (w 4) 8))
    (df : Forward w) (top : Shown (reads p) 8 (w 4, 8)) (w7 : w 7 = v)
    (point : OutPointAt (user p) (w 6) o heap) (fixed : Fixed (user p).writable (w 6, 36))
    (all : ∃ k, V.room v m (k + total)) (few : spent + V.cost ≤ total) :
    CoinSite V n w coins F' o heap where
  link := link
  df := df
  stack := stack
  top := top
  taken := taken_part h.mine part
  off f mem := (h.away f mem).mono_right part
  view := w7 ▸ h.view
  point := point
  still := .inl fixed
  room := w7 ▸ h.room all few

end BtcLean.Impl.ISA.X86.Chain
