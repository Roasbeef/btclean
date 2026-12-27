import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinView
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt

/-!
# The arguments of a call for one coin

The functions of `CCoinsViewCache` that ask for one coin get the view at A0 and the
outpoint at A1. Their callers give them about 64 KiB of stack, because a coin that
is not in the cache comes from the view below.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A call for the coin of the outpoint `o` with `n` bytes of stack. -/
structure CoinSite {p : Permissions} {H : Heap (Data p)} (V : CoinView p H) (n : Nat)
    (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint)
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - BitVec.ofNat 64 n, n)
  /-- The stack is in use. -/
  taken : H.Owned m (r 2 - BitVec.ofNat 64 n) n
  /-- The stack is apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 2 - BitVec.ofNat 64 n, n)
  /-- The view. -/
  view : V.holds (r 10) coins F m
  /-- The outpoint. -/
  point : OutPointAt p (r 11) o m
  /-- The call does not change the outpoint. -/
  still : Fixed p.writable (r 11, 36) ∨ H.Owned m (r 11) 36 ∧
    ∀ q ∈ F ++ [(r 2 - BitVec.ofNat 64 n, n)], Apart q (r 11, 36)
  /-- There is room for one coin. -/
  room : ∃ k, V.room (r 10) m (k + V.cost)

/-- A function that gets this call makes the call for the same coin itself. It has
stored its frame `Q`. -/
theorem CoinSite.next {p : Permissions} {H : Heap (Data p)} {V : CoinView p H} {n k : Nat}
    {r w : Nat → Word} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint}
    {m heap : Memory} {Q : Word × Nat} (h : CoinSite V n r coins F o m)
    (stores : Changes [Q] m heap) (same : Frozen p m heap)
    (part : Part Q (r 2 - BitVec.ofNat 64 n, n)) (link : (w 1).toNat % 2 = 0)
    (low : Part (w 2 - BitVec.ofNat 64 k, k) (r 2 - BitVec.ofNat 64 n, n))
    (stack : Owned p.readable p.writable 16 (w 2 - BitVec.ofNat 64 k, k)) (w10 : w 10 = r 10)
    (w11 : w 11 = r 11) : CoinSite V k w coins F o heap := by
  have own : H.Owned m Q.1 Q.2 := taken_part h.taken part
  have step := Since.changes (H := H) stores (by simpa using own)
  have off : ∀ q ∈ [] ++ [Q], ∀ f ∈ F, Apart q f := by
    simpa using fun a n mem => ((h.off (a, n) mem).mono_right part).symm
  have copy : Copy m heap (r 11) (r 11) 36 := by
    rcases h.still with fixed | ⟨mine, off⟩
    · exact fixed_copy same fixed
    · exact step.copy mine (by
        simpa using (off _ (List.mem_append_right _ (.head _))).mono part)
  have room : ∃ k, V.room (w 10) heap (k + V.cost) := by
    rw [w10]
    exact h.room.imp fun _ => V.room_after h.view step same (by simp) off _
  refine ⟨link, stack, taken_part (step.owned h.taken) low, fun f mem => (h.off f mem).mono_right
    low, ?_, by rw [w11]; exact h.point.copied copy, ?_, room⟩
  · rw [w10]
    exact V.after h.view step same (by simp) off
  · rw [w11]
    refine h.still.imp id fun ⟨mine, off⟩ => ⟨step.owned mine, fun q mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact off q (List.mem_append_left _ mem)
    · obtain rfl := List.mem_singleton.mp mem
      exact (off _ (List.mem_append_right _ (.head _))).mono low

end BtcLean.Impl.ISA.RV64.Chain
