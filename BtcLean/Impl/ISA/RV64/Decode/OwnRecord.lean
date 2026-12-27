import BtcLean.Impl.ISA.RV64.Decode.ArenaMade
import BtcLean.Impl.ISA.RV64.Decode.TxSite
import BtcLean.Impl.ISA.RV64.Decode.TxState

/-!
  # The transaction reader behind a call that stages a script

  Checked claims:

  * `ArenaOwn.after`, `ArenaOwn.record`: the function owns the script buffer after the
    call.
  * `TxSite.made`: the caller gets the script buffer back.
  * `budget_step`: the rest of the bytes pays for the other calls.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k k₁ n : Nat}
  {ks T W : List (Word × Nat)} {m heap : Memory} {a p : Word} {s t : Arena}

/-- The function owns the script buffer after a call that staged `n` bytes at `p`. -/
theorem ArenaOwn.after (h : ArenaOwn G S A sp ks W m a s)
    (was : Now G S A sp depth (ks ++ s.open) (ks ++ s.open) [] k m)
    (now : Now G S A sp depth (ks ++ s.open) (ks ++ s.open) [] k₁ heap)
    (step : ArenaStep G m heap a s t p n (8 * G.fee)) (fresh : Fresh G m heap [s.free] (p, n))
    (rest : Pool G S A sp (ks ++ s.open) (s.kept ++ W) heap)
    (same : ∀ q ∈ s.kept ++ W, Same q m heap) (paid : climb G s.size + 8 * G.fee ≤ k) :
    Now G S A sp depth ks ks [] (k - (climb G s.size + 8 * G.fee) + climb G t.size) heap ∧
      ArenaOwn G S A sp ks W heap a t ∧ Inside s.kept t.kept ∧ Inside [(p, n)] t.kept := by
  obtain ⟨own, old, new⟩ := h.next was now step fresh rest same
  have room := was.room
  have more := step.room
  refine ⟨(now.drop_pool).credit (by omega), own, old, fun q mem x hit => ?_⟩
  obtain rfl := List.mem_singleton.mp mem
  exact new x hit

/-- The ranges `T` also go back to the pool. -/
theorem ArenaOwn.record (h : ArenaOwn G S A sp (ks ++ T) W m a s)
    (parts : T.Pairwise Apart ∧ ∀ q ∈ T, Away q ks)
    (was : Now G S A sp depth (ks ++ T ++ s.open) (ks ++ T ++ s.open) [] k m)
    (now : Now G S A sp depth (ks ++ T ++ s.open) (ks ++ T ++ s.open) [] k₁ heap)
    (step : ArenaStep G m heap a s t p n (8 * G.fee)) (fresh : Fresh G m heap [s.free] (p, n))
    (rest : Pool G S A sp (ks ++ T ++ s.open) (s.kept ++ W) heap)
    (same : ∀ q ∈ s.kept ++ W, Same q m heap) (paid : climb G s.size + 8 * G.fee ≤ k) :
    Now G S A sp depth ks ks [] (k - (climb G s.size + 8 * G.fee) + climb G t.size) heap ∧
      ArenaOwn G S A sp ks (T ++ W) heap a t ∧ Inside s.kept t.kept ∧
        Inside [(p, n)] t.kept := by
  obtain ⟨rich, own, old, new⟩ := h.after was now step fresh rest same paid
  obtain ⟨now, own⟩ := own.put rich parts
  exact ⟨now, own, old, new⟩

/-- The caller gets the script buffer back. -/
theorem TxSite.made {pool r : Nat → Word} {start m₀ : Memory} {ws old w l new : List (Word × Nat)}
    {cost : Nat} (site : TxSite G S pool r start ws old)
    (own : ArenaOwn G S ⟨r 2, ws, cost, m₀⟩ (r 2 + 18446744073709551136#64)
      (txFrame r :: txRanges r) W heap a t)
    (now : Now G S ⟨r 2, ws, cost, m₀⟩ (r 2 + 18446744073709551136#64) depth w l new k heap) :
    ArenaMade G m₀ heap a old W t := by
  refine own.made now (fun x low high => ⟨_, .head _, ?_⟩) site.writes
  dsimp only at high
  unfold Hits txFrame
  dsimp only
  bv_omega

/-- The rest of the bytes pays for the other calls. -/
theorem budget_step {rate spare old new used : Nat} {fee c d : Nat} (two : 2 ≤ rate)
    (less : new + n < old)
    (paid : c + 8 * (old * fee) + rate * old + 2 * used + spare ≤ k) :
    c + 8 * fee ≤ k ∧ d + 8 * (new * fee) + rate * new + 2 * (used + n) + spare ≤
      k - (c + 8 * fee) + d := by
  have one : (new + 1) * fee ≤ old * fee := Nat.mul_le_mul_right _ (by omega)
  have more : rate * (new + n) ≤ rate * old := Nat.mul_le_mul_left _ (by omega)
  have twice : 2 * n ≤ rate * n := Nat.mul_le_mul_right _ two
  rw [Nat.mul_add] at more
  rw [Nat.add_mul, Nat.one_mul] at one
  omega

end BtcLean.Impl.ISA.RV64.Decode
