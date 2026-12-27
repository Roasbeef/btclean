import BtcLean.Impl.ISA.RV64.Decode.BlockState
import BtcLean.Impl.ISA.RV64.Decode.BlockTail

/-!
  # The block reader of btcd on RV64: an early return with an error

  Checked claims:

  * `BlockTail.refuse`: before the function has read a transaction, a return path with an error
    in the frame returns this error and keeps all promises to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r u pool : Nat → Word} {m m₀ : Memory} {p e o : Word}
  {cost k : Nat} {out : (Nat → Word) → Memory → Prop}

/-- The function returns an error before it has read a transaction. -/
theorem BlockTail.refuse (tail : BlockTail G S pool o) (lib : BlockLibrary G S pool)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost)
    (frame : BlockFrame G S r p m)
    (now : Now G S ⟨r 2, blockRanges r, cost, m₀⟩ (r 2 + 18446744073709551320#64) (blockDepth G)
      ((p, 8) :: blockFrame r :: blockRanges r) ((p, 8) :: blockFrame r :: blockRanges r) [(p, 8)]
      k m)
    (buf : Owned G.p.readable G.p.writable 1 (p, 8))
    (apart : Away (p, 8) (blockFrame r :: blockRanges r))
    (result : readLE m (r 2 + 18446744073709551440#64) 8 = e) (bad : e ≠ 0#64) (paid : G.fee ≤ k)
    (u2 : u 2 = r 2 + 18446744073709551320#64) (u27 : u 27 = G.thread)
    (next : ∀ q heap, q 10 ≠ 0#64 → out q heap) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + o, u, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out) := by
  have new := now.made _ (.head _)
  have both : Now G S ⟨r 2, blockRanges r, cost, m₀⟩ (r 2 + 18446744073709551320#64) (blockDepth G)
      ([blockFrame r] ++ [(p, 8)]) ([blockFrame r] ++ [(p, 8)]) [(p, 8)] k m :=
    now.less (by simp only [List.cons_append, List.nil_append]; region)
      (by simp only [List.cons_append, List.nil_append]; region) (by region) le_rfl le_rfl
  have hold := both.pool (List.forall_mem_singleton.mpr
    fun s mem => apart s (List.mem_singleton.mp mem ▸ .head _))
  refine Leads.mono (tail r u m₀ m m₀ p e cost cost k _ [] [] _ out lib frame ready both.drop_pool
    hold (fun _ mem => nomatch mem) buf (new.off now.first fun _ mem => nomatch mem)
    (fun x live _ hit => ?_) result paid u2 u27 fun q heap q10 _ _ _ => next q heap (q10 ▸ bad))
    fun _ => Gave.returned
  obtain ⟨_, mem, _⟩ := (new x hit).2.2.2 live
  cases mem

end BtcLean.Impl.ISA.RV64.Decode
