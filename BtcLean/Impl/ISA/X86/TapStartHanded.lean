import BtcLean.Impl.ISA.X86.TapStartStore
import BtcLean.Impl.ISA.X86.TreePathPassed

/-!
  # The engine before the leaf hash of a tapscript is stored on x86-64

  The first part of verifyWitnessProgram for a script path treats the engine as an
  input. The last part changes the engine. This module goes from the one view to the
  other.

  Checked claims:
  * `handed`: the changes since the entry are the pointer to the Taproot data and the
    frame. The function owns the new Taproot data.
  * `handed_engine`: the words of the engine are those at the entry, and the engine has
    the pointer to the Taproot data.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.ScriptHash (inner)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine engineWrites)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (InVerify Seat touched verifyArea)
open BtcLean.Impl.ISA.X86.WitnessTree (Joined)

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {E l l0 : Fields}
  {sp g link vm wit cap o data len room main : Word} {d n k cost : Nat} {start m : Memory}
  {t u : State} {rs : List (Word × Nat)} {Q : State → Prop} {v : Setup}

/-- What the last part of the function may change: the pointer to the Taproot data, the
records of the end of a script, and the main stack. -/
abbrev tapWrites (vm main : Word) : List (Word × Nat) :=
  (vm + 424#64, 8) :: engineWrites vm main

/-- The state of the function for its last part. -/
theorem handed (b : Stage p H layout rs sp g d I start m l0 0 m)
    (own : Seat p H ⟨sp, d, layout.top⟩ I vm m) (mine : (vm + 424#64, 8) ∈ rs)
    (h : WitnessKeyPath.Filled p H sp g d I vm o wit cap link data len room n k m t)
    (hu : InVerify p H sp g d (Joined I vm o) t.mem t.mem Q l cost u) :
    Stage p H layout rs sp g d I start m l (H.charge 72 + cost) u.mem ∧
      GoOwned p H ⟨sp, d, layout.top⟩ I o 72 u.mem := by
  have late : GoEffect p writerAssert H sp (touched vm sp) cost t.mem u.mem := by
    refine hu.locals.effect.mono fun r mem => ?_
    simp only [verifyArea, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(sp, 384), by simp, 0, rfl, le_rfl⟩
    exact ⟨_, by simp, .refl _⟩
  have effect := h.effect.trans late
  refine ⟨⟨⟨b.kept.frame.after effect fun x mem q one => ?_, .refl, hu.locals.holds,
    hu.locals.inside⟩, effect.mono fun r mem => ?_⟩, h.new.after late.grown⟩
  · simp only [touched, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · have := own.apart x mem
      dsimp only
      bv_omega
    · simpa [word] using b.kept.frame.spare (l := 0) (n := 384) (show 0 + 384 ≤ 424 by decide) x mem
    exact b.kept.frame.spare (l := 392) (n := 32) le_rfl x mem
  simp only [touched, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, List.mem_append_left _ mine, .refl _⟩
  · exact ⟨_, List.mem_append_right _ (.head _), .refl _⟩
  exact ⟨_, List.mem_append_right _ (.tail _ (.head _)), .refl _⟩

/-- The engine for the last part of the function. -/
theorem handed_engine (own : Seat p H ⟨sp, d, layout.top⟩ I vm m)
    (e : Engine p H ⟨sp, d, layout.top⟩ I m vm main E) (low : ∀ q ∈ E, q.1 + q.2.1 ≤ 424)
    (h : WitnessKeyPath.Filled p H sp g d I vm o wit cap link data len room n k m t)
    (hu : InVerify p H sp g d (Joined I vm o) t.mem t.mem Q l cost u) :
    Engine p H ⟨sp, d, layout.top⟩ I u.mem vm main (E ++ [(424, 8, o)]) := by
  have grown := (h.effect.grown).trans hu.locals.effect.grown
  have same (off k : Nat) (fits : off + k ≤ 440) :
      readLE u.mem (vm + word off) k = readLE t.mem (vm + word off) k :=
    read_kept (fun x mem => hu.locals.frame.same x (.inl mem)) (inner own.read.1 (by omega))
  refine { (e.forget (F := []) nofun) with
    whole := ⟨e.whole.1, e.whole.2.1.mono fun _ s => s.grown grown, e.whole.2.2⟩
    own := fun r mem => (e.own r mem).after grown
    table := e.table.after grown
    fields := fun q mem => ?_
    inside := fun q mem => ?_ }
  · rcases List.mem_append.mp mem with mem | mem
    · have fits := low q mem
      refine (same q.1 q.2.1 (by omega)).trans (Eq.trans ?_ (e.fields q mem))
      refine read_kept h.same ⟨by have := (own.read.field q.1 q.2.1 (by omega)).1; omega,
        fun i hi => .inr ?_⟩
      change (vm + word q.1 + word i - vm).toNat < 424
      dsimp only [word]
      bv_omega
    obtain rfl := List.mem_singleton.mp mem
    exact (same 424 8 (by decide)).trans h.held
  rcases List.mem_append.mp mem with mem | mem
  · exact (low q mem).trans (by decide)
  obtain rfl := List.mem_singleton.mp mem
  exact (by decide : 424 + 8 ≤ 440)

end BtcLean.Impl.ISA.X86.WitnessStart
