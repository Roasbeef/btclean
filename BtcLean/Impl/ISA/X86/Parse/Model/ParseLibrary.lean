import BtcLean.Impl.ISA.X86.Chain.CoreModel.ModelLibrary
import BtcLean.Impl.ISA.X86.Parse.FailLibrary

/-!
  # One library with all outside functions of Core's block reader on x86-64

  The block reader calls the C library, the allocator, the hasher and the functions that build
  a read failure. The proofs assume a contract for each. Here one library satisfies all of them.

  Checked claims:
  * `failLibrary_live`: every admitted call of the functions for failures has a reply.
  * `parseLibrary_covers`, `parseLibrary_fail`: the library meets each contract.
  * `parseLibrary_frozen`: a call changes writable bytes only.
-/

namespace BtcLean.Impl.ISA.X86.Parse.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (frozen_taken)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open CoreSha (Back)
open Chain Chain.CoreModel Wide

variable {p : Permissions} {H : Heap (UserData p)} {kind : Word} {s t : State}

/-- The library. The category for stream errors is at `kind`. -/
def parseLibrary (H : Heap (UserData p)) (kind : Word) : Library where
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
theorem failLibrary_live (good : CoreModel.Allocator p H) (h : (failLibrary H kind).ready s) :
    ∃ t, (failLibrary H kind).reply s t := by
  obtain ⟨f, at_, entry, needs⟩ := h
  have only {g : FailService} (other : s.pc = g.base) : g = f :=
    FailService.base_inj (other.symm.trans at_)
  have back (value : Word) : Back s ⟨BtcLean.Impl.Btcd.RiscV.readLE s.mem (s.regs 4) 8,
      put (put s.regs 4 (s.regs 4 + 8)) 0 value, s.flags, s.mem, s.fsBase⟩ := by
    refine ⟨rfl, rfl, fun j mem => ?_, rfl, entry.direction⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  cases f with
  | allocate =>
    obtain ⟨size, k, room⟩ := needs
    obtain ⟨t, reply, effect⟩ := good.live
      ⟨HeapService.malloc.base, s.regs, s.flags, s.mem, s.fsBase⟩
      ⟨.malloc, rfl, ⟨entry.aligned, entry.link, entry.direction, entry.scratch⟩,
        by rw [size]; decide, by rw [size]; decide, k, by rw [size]; exact room⟩
    refine ⟨t, ⟨reply.pc, reply.top, reply.kept, reply.tls, reply.direction⟩, fun g other => ?_⟩
    obtain rfl := only other
    have grant := effect .malloc rfl
    dsimp only [HeapService.effect] at grant
    rw [size] at grant
    obtain ⟨fresh, aligned, nonzero, fits, kept, taken, live, blocks, room⟩ := grant
    exact ⟨fresh, aligned, nonzero, fits, kept, taken, live, blocks, room⟩
  | category =>
    refine ⟨_, back kind, fun g other => ?_⟩
    obtain rfl := only other
    exact ⟨.refl, rfl⟩
  | describe =>
    refine ⟨_, back 0, fun g other => ?_⟩
    obtain rfl := only other
    exact fun _ own _ => ⟨rfl, own⟩

/-- Such a call changes writable bytes only. -/
theorem failLibrary_frozen (ready : (failLibrary H kind).ready s)
    (reply : (failLibrary H kind).reply s t) : Frozen (user p) s.mem t.mem := by
  obtain ⟨f, at_, entry, needs⟩ := ready
  have effect := reply.2 f at_
  have stack : ∀ r ∈ failStack s, Span (user p).writable r.1 r.2 :=
    List.forall_mem_singleton.mpr entry.scratch.2
  cases f with
  | allocate => exact frozen_taken stack effect.kept
  | category => exact frozen_taken stack effect.1.kept
  | describe =>
    exact frozen_taken (List.forall_mem_cons.mpr ⟨needs.1.write, stack⟩)
      fun x own out => (effect x own out).1

/-- The library meets each contract of the model. -/
theorem parseLibrary_covers (good : CoreModel.Allocator p H) (k : CoreModel.Part) :
    (parseLibrary H kind).Covers (k.library H (· = 0)) := fun s ready => by
  obtain ⟨inside, ⟨t, live⟩, allowed⟩ :=
    coreLibrary_covers (shows := (· = 0)) (now := 0) good rfl (by decide) k s ready
  exact ⟨.inl inside, ⟨t, fun _ => live, fun two => (not_both inside two).elim⟩,
    fun t reply => allowed t (reply.1 inside)⟩

/-- It meets the contract of the functions for failures. -/
theorem parseLibrary_fail (good : CoreModel.Allocator p H) :
    (parseLibrary H kind).Covers (failLibrary H kind) := fun s ready => by
  obtain ⟨t, live⟩ := failLibrary_live good ready
  exact ⟨.inr ready, ⟨t, fun one => (not_both one ready).elim, fun _ => live⟩,
    fun t reply => reply.2 ready⟩

/-- A call changes writable bytes only. -/
theorem parseLibrary_frozen (good : CoreModel.Allocator p H)
    (ready : (parseLibrary H kind).ready s) (reply : (parseLibrary H kind).reply s t) :
    Frozen (user p) s.mem t.mem :=
  ready.elim (fun one => coreLibrary_frozen good one (reply.1 one))
    fun two => failLibrary_frozen two (reply.2 two)

end BtcLean.Impl.ISA.X86.Parse.Model
