import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptSite

/-!
# The caches for scripts together with other memory

`ConnectBlock` changes some objects of its caller before the loop, such as the counters of the
node. The loop leaves them alone. Its proof has one list for all memory that belongs to the caller:
the ranges of the caches. Here this list gets the ranges of the other objects, and the state of the
caches gets the claim that these objects are as they were in the memory `m₁`.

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

/-- The caches with the other ranges `S`, whose bytes are those of the memory `m₁`. -/
def ScriptCaches.wide (K : ScriptCaches p H) (S : List (Word × Nat)) (m₁ : Memory) :
    ScriptCaches p H where
  place := K.place
  ranges := K.ranges ++ S
  holds m := K.holds m ∧ Frozen p m₁ m ∧ ∀ q ∈ S, Copy m₁ m q.1 q.1 q.2
  covers := K.covers
  need := K.need
  after h same copies := ⟨K.after h.1 same fun q mem => copies q (List.mem_append_left _ mem),
    h.2.1.trans same, fun q mem i lt =>
      (copies q (List.mem_append_right _ mem) i lt).trans (h.2.2 q mem i lt)⟩

/-- The function may change more in this contract. -/
theorem ChecksScripts.wide (h : ChecksScripts V K lib flags m₀) {S : List (Word × Nat)}
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (gaps : ∀ s ∈ S, ∀ q ∈ K.ranges, Apart s q) (m₁ : Memory) :
    ChecksScripts V (K.wide S m₁) lib flags m₀ := by
  intro r tx utxos coins F m later site
  have more : ∀ q ∈ scriptRanges K r, q ∈ scriptRanges (K.wide S m₁) r := fun q mem => by
    simp only [scriptRanges, List.mem_cons, ScriptCaches.wide, List.mem_append] at mem ⊢
    tauto
  have extra : ∀ s ∈ S, s ∈ (K.wide S m₁).ranges := fun s mem => List.mem_append_right _ mem
  have inside : ∀ q ∈ scriptRanges K r, ∃ g ∈ scriptRanges (K.wide S m₁) r, Part q g :=
    fun q mem => ⟨q, more q mem, .refl⟩
  refine ((h later { site with
    taken := fun q mem => site.taken q (more q mem)
    off := fun q mem => site.off q (more q mem)
    gaps := fun q mem => site.gaps q (List.mem_append_left _ mem)
    caches := site.caches.1 }).frozen keep).mono ?_
  rintro t ⟨⟨back, keeps, step, F', G, grown, view, caches, rest⟩, still⟩
  refine ⟨back, keeps.parts fun q mem => ?_, step.parts inside, F', G, grown, view,
    ⟨caches, site.caches.2.1.trans still, fun q mem i lt => ?_⟩, rest⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact ⟨q, List.mem_append_left _ mem, .refl⟩
    · exact ⟨q, List.mem_append_right _ (more q mem), .refl⟩
  · have wide := extra q mem
    obtain ⟨one, two, three⟩ := site.gaps q wide
    have all : q ∈ scriptRanges (K.wide S m₁) r := .tail _ (.tail _ (.tail _ wide))
    refine (step.copy (site.taken q all) (fun f hit => ?_) i lt).trans (site.caches.2.2 q mem i lt)
    rcases List.mem_append.mp hit with hit | hit
    · exact site.off q all f hit
    · simp only [scriptRanges, List.mem_cons] at hit
      rcases hit with rfl | rfl | rfl | hit
      · exact one.symm
      · exact two.symm
      · exact three.symm
      · exact (gaps q mem f hit).symm

end BtcLean.Impl.ISA.RV64.Chain
