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

Checked claims:

* `CoinSite.next`: a function that gets such a call makes one for the same coin.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (OutPointAt Since ViewModel fixed_copy taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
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

/-- A function that gets this call makes the call for the same coin itself. It has
stored its frame `Q`. -/
theorem CoinSite.next {p : Permissions} {H : Heap (UserData p)} {V : CoinView p H} {n k : Nat}
    {r w : Nat → Word} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint}
    {m heap : Memory} {Q : Word × Nat} (h : CoinSite V n r coins F o m)
    (stores : Changes [Q] m heap) (same : Frozen (user p) m heap)
    (part : Part Q (r 4 - BitVec.ofNat 64 n, n + 8)) (link : Canonical (readLE heap (w 4) 8))
    (df : Forward w) (top : Shown (reads p) 8 (w 4, 8))
    (low : Part (w 4 - BitVec.ofNat 64 k, k + 8) (r 4 - BitVec.ofNat 64 n, n + 8))
    (stack : Owned (reads p) (writes p) 16 (w 4 - BitVec.ofNat 64 k, k)) (w7 : w 7 = r 7)
    (w6 : w 6 = r 6) : CoinSite V k w coins F o heap := by
  have own : H.Owned m Q.1 Q.2 := taken_part h.taken part
  have step := Since.changes (H := H) stores (by simpa using own)
  have off : ∀ q ∈ [] ++ [Q], ∀ f ∈ F, Apart q f := by
    simpa using fun a n mem => ((h.off (a, n) mem).mono_right part).symm
  have copy : Copy m heap (r 6) (r 6) 36 := by
    rcases h.still with fixed | ⟨mine, off⟩
    · exact fixed_copy (p := user p) same fixed
    · exact step.copy mine (by
        simpa using (off _ (List.mem_append_right _ (.head _))).mono part)
  have room : ∃ k, V.room (w 7) heap (k + V.cost) := by
    rw [w7]
    exact h.room.imp fun _ => V.room_after h.view step same (by simp) off _
  refine ⟨link, df, stack, top, taken_part (step.owned h.taken) low, fun f mem =>
    (h.off f mem).mono_right low, ?_, by rw [w6]; exact h.point.copied copy, ?_, room⟩
  · rw [w7]
    exact V.after h.view step same (by simp) off
  · rw [w6]
    refine h.still.imp id fun ⟨mine, off⟩ => ⟨step.owned mine, fun q mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact off q (List.mem_append_left _ mem)
    · obtain rfl := List.mem_singleton.mp mem
      exact (off _ (List.mem_append_right _ (.head _))).mono low

end BtcLean.Impl.ISA.X86.Chain
