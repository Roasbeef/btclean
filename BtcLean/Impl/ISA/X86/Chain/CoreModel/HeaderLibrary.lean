import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.CoreModel.Kept
import BtcLean.Impl.ISA.X86.Chain.CoreModel.Library

/-!
  # The library of the model with the log, on x86-64

  `AcceptBlockHeader` also calls functions of the log. Here one library satisfies their
  contract and all contracts for the other functions.

  Checked claims:
  * `headerLibrary_covers`, `headerLibrary_log`: the library meets each contract.
  * `headerLibrary_frozen`: a call changes writable bytes only.
  * `header_cover`: it has all outside functions of `AcceptBlockHeader`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain (Since)
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (LogCall)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (frozen_taken)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open AcceptHeader
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {shows : Nat → Prop} {log c : Word}
  {s t : State} {now : Nat}

/-- The library. The log is at `log` and the `ChainstateManager` at `c`. -/
def headerLibrary (H : Heap (UserData p)) (shows : Nat → Prop) (log c : Word) : Library where
  ready s := (coreLibrary H shows).ready s ∨ (logLibrary H log c).ready s
  reply s t := ((coreLibrary H shows).ready s → (coreLibrary H shows).reply s t) ∧
    ((logLibrary H log c).ready s → (logLibrary H log c).reply s t)

private theorem apart_entries (f : LogCall) (k : Part) : AcceptHeader.base f ∉ k.entries := by
  cases f <;> cases k <;> decide

/-- No function of the log is in the other parts. -/
private theorem not_both (one : (coreLibrary H shows).ready s)
    (two : (logLibrary H log c).ready s) : False := by
  obtain ⟨k, ready⟩ := one
  obtain ⟨_, f, at_, _⟩ := two
  exact apart_entries f k (at_ ▸ k.entry ready)

/-- The library meets each contract. -/
theorem headerLibrary_covers (good : Allocator p H) (some : shows now) (small : now < 2 ^ 33)
    (k : Part) : (headerLibrary H shows log c).Covers (k.library H shows) := fun s ready => by
  obtain ⟨inside, ⟨t, live⟩, allowed⟩ := coreLibrary_covers good some small k s ready
  exact ⟨.inl inside, ⟨t, fun _ => live, fun two => (not_both inside two).elim⟩,
    fun t reply => allowed t (reply.1 inside)⟩

/-- It meets the contract of the log. -/
theorem headerLibrary_log : (headerLibrary H shows log c).Covers (logLibrary H log c) :=
  fun s ready => by
    obtain ⟨t, live⟩ := logLibrary_live H s ready
    exact ⟨.inr ready, ⟨t, fun one => (not_both one ready).elim, fun _ => live⟩,
      fun t reply => reply.2 ready⟩

private theorem since_frozen {d : Nat} {rs : List (Word × Nat)} {m heap : Memory}
    (own : ∀ r ∈ rs, Span (user p).writable r.1 r.2) (h : Since H [] rs d m heap) :
    Frozen (user p) m heap :=
  frozen_taken own fun x mine out => (h.keeps x mine out).1

/-- A call changes writable bytes only. -/
theorem headerLibrary_frozen (good : Allocator p H) (ready : (headerLibrary H shows log c).ready s)
    (reply : (headerLibrary H shows log c).reply s t) : Frozen (user p) s.mem t.mem := by
  rcases ready with ready | ready
  · exact coreLibrary_frozen good ready (reply.1 ready)
  obtain ⟨_, effect⟩ := reply.2 ready
  obtain ⟨entry, f, at_, site⟩ := ready
  have effect := effect f at_
  have stack : Span (user p).writable (s.regs 4 - 16384#64) 16384 := entry.scratch.2
  by_cases builds : f.builds = true
  · rw [Effect, ite_eq_left builds] at effect
    exact since_frozen (List.forall_mem_cons.mpr ⟨(site.place builds).1.write,
      List.forall_mem_singleton.mpr stack⟩) effect.1
  · rw [Effect, ite_eq_right builds] at effect
    exact since_frozen (List.forall_mem_singleton.mpr stack) effect.1

/-- The library has all outside functions of `AcceptBlockHeader`. -/
theorem header_cover (good : Allocator p H) (some : shows now) (small : now < 2 ^ 33) :
    Cover p (headerLibrary H shows log c) H shows log c :=
  have part (k : Part) := headerLibrary_covers (log := log) (c := c) good some small k
  { header := ⟨part .heap, part .text, part .sha⟩
    context := ⟨part .heap, part .text, part .clock, part .format⟩
    index := ⟨part .sha, part .heap, part .growth, part .tree⟩
    makers := part .makers
    log := headerLibrary_log }

end BtcLean.Impl.ISA.X86.Chain.CoreModel
