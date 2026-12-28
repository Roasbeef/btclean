import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.BestTactic

/-!
  # The status of a new block in btcd's connectBestChain

  Checked claims:
  * `leads_bestKnown`: the function skips the checks of a block that is known to be valid.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {C : CoinView} {A : Activation}
  {old : List (Word × Nat)} {u q : Nat → Word} {m : Memory} {i v t : Word} {s : BestStore}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState} {e depth : Nat}

set_option maxRecDepth 65536 in
/-- The function reads the status of the block. -/
theorem leads_bestKnown (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (code : Linked G.p BtcdIndexRV64.image m) (parts : Linked G.p ConnectPart.image m)
    (deep : G.deep + 512 ≤ depth) (mem : (u 11 + 112#64, 1) ∈ s.status)
    (run : BestRun G V C S A old u i v s t l W c depth e q m) :
    Leads G.p G.lib ⟨0x2e0fe6#64, q, m⟩ fun x =>
      x.pc = (if W (u 11) &&& 2#64 = 0#64 then 0x2e1012#64 else 0x2e1170#64) ∧
      readLE x.mem (bestFlag u) 8 = (if W (u 11) &&& 2#64 = 0#64 then 0#64 else 1#64) ∧
      BestRun G V C S A old u i v s t l W c depth e x.regs x.mem := by
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  delta bestRanges at away
  best_facts
  go_run
  best_call (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).status lib coins code deep ?_ ?_ ?_
    with q₁ heap value
  go_run
  by_cases valid : W (u 11) &&& 2#64 = 0#64
  · have zero : ¬0 < (W (u 11) &&& 2#64).toNat := by simp [valid]
    simp only [ite_eq_right zero, ite_eq_left valid,
      show (0#64 &&& 255#64 : Word) = 0#64 from rfl]
    refine .done ⟨rfl, ?_, ?_⟩ <;> dsimp only
    · delta bestFlag
      simp only [readMemory]
    · exact run.scratch lib coins (by region) rfl rfl
  · have some : 0 < (W (u 11) &&& 2#64).toNat :=
      Nat.pos_of_ne_zero fun h => valid (BitVec.eq_of_toNat_eq h)
    simp only [ite_eq_left some, ite_eq_right valid,
      show (1#64 &&& 255#64 : Word) = 1#64 from rfl, show ¬(1#64 : Word) = 0#64 by decide]
    refine .done ⟨rfl, ?_, ?_⟩ <;> dsimp only
    · delta bestFlag
      simp only [readMemory]
    · exact run.scratch lib coins (by region) rfl rfl

end BtcLean.Impl.ISA.RV64.Chain
