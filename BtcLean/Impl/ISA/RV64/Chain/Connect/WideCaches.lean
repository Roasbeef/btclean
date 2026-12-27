import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptSite

/-!
# The caches for scripts together with other memory

`ConnectBlock` changes some objects of its caller before the loop, such as the counters of the
node. The loop leaves them alone. Its proof has one list for all memory that belongs to the caller:
the ranges of the caches. Here this list gets the ranges of the other objects.

Checked claims:

* `ChecksScripts.wide`: `CheckInputScripts` keeps its behavior with more ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Script (Flags)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {flags : Flags} {m₀ : Memory}

/-- The caches with the other ranges `S`. -/
def ScriptCaches.wide (K : ScriptCaches p H) (S : List (Word × Nat)) : ScriptCaches p H where
  place := K.place
  ranges := K.ranges ++ S
  holds := K.holds
  covers := K.covers
  need := K.need
  after h same copies := K.after h same fun q mem => copies q (List.mem_append_left _ mem)

/-- The function may change more in this contract. -/
theorem ChecksScripts.wide (h : ChecksScripts V K lib flags m₀) (S : List (Word × Nat)) :
    ChecksScripts V (K.wide S) lib flags m₀ := by
  intro r tx utxos coins F m later site
  have more : ∀ q ∈ scriptRanges K r, q ∈ scriptRanges (K.wide S) r := fun q mem => by
    simp only [scriptRanges, List.mem_cons, ScriptCaches.wide, List.mem_append] at mem ⊢
    tauto
  have inside : ∀ q ∈ scriptRanges K r, ∃ g ∈ scriptRanges (K.wide S) r, Part q g :=
    fun q mem => ⟨q, more q mem, .refl⟩
  refine (h later { site with
    taken := fun q mem => site.taken q (more q mem)
    off := fun q mem => site.off q (more q mem)
    gaps := fun q mem => site.gaps q (List.mem_append_left _ mem) }).mono ?_
  rintro t ⟨back, keeps, step, rest⟩
  refine ⟨back, keeps.parts fun q mem => ?_, step.parts inside, rest⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨q, List.mem_append_left _ mem, .refl⟩
  · exact ⟨q, List.mem_append_right _ (more q mem), .refl⟩

end BtcLean.Impl.ISA.RV64.Chain
