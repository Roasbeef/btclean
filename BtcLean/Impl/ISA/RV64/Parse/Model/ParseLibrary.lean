import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Arena
import BtcLean.Impl.ISA.RV64.Parse.FailLibrary

/-!
  # One library with all outside functions of Core's block reader

  The block reader calls the C library, the allocator, the hasher and the functions that build
  a read failure. The proofs assume a contract for each. Here one library satisfies all of them.

  Checked claims:
  * `failLibrary_live`: every admitted call of the functions for failures has a reply.
  * `parseLibrary_covers`, `parseLibrary_fail`: the library meets each contract.
  * `parseLibrary_frozen`: a call changes writable bytes only.
-/

namespace BtcLean.Impl.ISA.RV64.Parse.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data HeapService heapLibrary)
open Chain Chain.CoreModel Wide

variable {p : Permissions} {H : Heap (Data p)} {kind : Word} {s t : State}

/-- The library. The category for stream errors is at `kind`. -/
def parseLibrary (H : Heap (Data p)) (kind : Word) : Library where
  ready s := (coreLibrary H (· = 0)).ready s ∨ (failLibrary H kind).ready s
  reply s t := ((coreLibrary H (· = 0)).ready s → (coreLibrary H (· = 0)).reply s t) ∧
    ((failLibrary H kind).ready s → (failLibrary H kind).reply s t)

private theorem apart_entries (f : FailService) (k : CoreModel.Part) : f.base ∉ k.entries := by
  cases f <;> cases k <;> decide

private theorem not_both (one : (coreLibrary H (· = 0)).ready s)
    (two : (failLibrary H kind).ready s) : False := by
  obtain ⟨k, ready⟩ := one
  obtain ⟨f, at_, _⟩ := two
  exact apart_entries f k (at_ ▸ k.entry ready)

/-- Every admitted call of the functions for failures has a reply. -/
theorem failLibrary_live (good : Allocator p H) (h : (failLibrary H kind).ready s) :
    ∃ t, (failLibrary H kind).reply s t := by
  obtain ⟨f, at_, entry, needs⟩ := h
  have only {g : FailService} (other : s.pc = g.base) : g = f :=
    FailService.base_inj (other.symm.trans at_)
  cases f with
  | allocate =>
    obtain ⟨size, k, room⟩ := needs
    obtain ⟨t, back, effect⟩ := good.live ⟨HeapService.malloc.base, s.regs, s.mem⟩
      ⟨.malloc, rfl, ⟨entry.aligned, entry.link, entry.scratch⟩, by rw [size]; decide,
        by rw [size]; decide, k, by rw [size]; exact room⟩
    refine ⟨t, ⟨back.pc, back.top, back.kept⟩, fun g other => ?_⟩
    obtain rfl := only other
    have grant := effect .malloc rfl
    dsimp only [HeapService.effect] at grant
    rwa [size] at grant
  | category =>
    refine ⟨⟨s.regs 1, fun j => if j = 10 then kind else s.regs j, s.mem⟩,
      ⟨rfl, rfl, fun j mem => ite_eq_right ?_⟩, fun g other => ?_⟩
    · rintro rfl
      exact absurd mem (by decide)
    · obtain rfl := only other
      exact ⟨.refl, rfl⟩
  | describe =>
    refine ⟨⟨s.regs 1, s.regs, s.mem⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, fun g other => ?_⟩
    obtain rfl := only other
    exact fun _ own _ => ⟨rfl, own⟩

/-- Such a call changes writable bytes only. -/
theorem failLibrary_frozen (ready : (failLibrary H kind).ready s)
    (reply : (failLibrary H kind).reply s t) : Frozen p s.mem t.mem := by
  obtain ⟨f, at_, entry, needs⟩ := ready
  have effect := reply.2 f at_
  have stack : ∀ r ∈ CoreSpend.heapScratch s, Span p.writable r.1 r.2 :=
    List.forall_mem_singleton.mpr entry.scratch.2
  cases f with
  | allocate => exact frozen_taken stack effect.kept
  | category => exact frozen_taken stack effect.1.kept
  | describe =>
    exact frozen_taken (List.forall_mem_cons.mpr ⟨needs.1.write, stack⟩)
      fun x own out => (effect x own out).1

/-- The library meets each contract of the model. -/
theorem parseLibrary_covers (good : Allocator p H) (k : CoreModel.Part) :
    (parseLibrary H kind).Covers (k.library H (· = 0)) := fun s ready => by
  obtain ⟨inside, ⟨t, live⟩, allowed⟩ :=
    coreLibrary_covers (shows := (· = 0)) (now := 0) good rfl (by decide) k s ready
  exact ⟨.inl inside, ⟨t, fun _ => live, fun two => (not_both inside two).elim⟩,
    fun t reply => allowed t (reply.1 inside)⟩

/-- It meets the contract of the functions for failures. -/
theorem parseLibrary_fail (good : Allocator p H) :
    (parseLibrary H kind).Covers (failLibrary H kind) := fun s ready => by
  obtain ⟨t, live⟩ := failLibrary_live good ready
  exact ⟨.inr ready, ⟨t, fun one => (not_both one ready).elim, fun _ => live⟩,
    fun t reply => reply.2 ready⟩

/-- A call changes writable bytes only. -/
theorem parseLibrary_frozen (good : Allocator p H) (ready : (parseLibrary H kind).ready s)
    (reply : (parseLibrary H kind).reply s t) : Frozen p s.mem t.mem :=
  ready.elim (fun one => coreLibrary_frozen good one (reply.1 one))
    fun two => failLibrary_frozen two (reply.2 two)

end BtcLean.Impl.ISA.RV64.Parse.Model
