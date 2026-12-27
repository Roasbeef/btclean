import BtcLean.Impl.ISA.Core.ShaHiding
import BtcLean.Impl.ISA.X86.Blind
import BtcLean.Impl.ISA.X86.CoreShaLibrary

/-!
  # Hashing behind the view of a caller on x86-64

  A caller that cannot reach some ranges calls a function that hashes. The
  function works on the full memory. The caller's contract speaks about the
  view without these ranges.

  Checked claims:
  * If the reply meets the contract on the view, it also meets the contract on
    the full memory.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core (hide_argument hide_outputBytes hide_scriptData hide_scriptLength)

variable {q p : Permissions} {rs : List (Word × Nat)} {blank : Memory} {s t : State}

/-- The functions that hash. -/
theorem CoreSha.revealed (blind : q.Blind rs) (same : Same rs s.mem t.mem)
    (ready : (CoreSha.library q).ready (hidden rs blank s))
    (reply : (CoreSha.library q).reply (hidden rs blank s) (hidden rs blank t)) :
    (CoreSha.library p).reply s t := by
  obtain ⟨k, entry, needs⟩ := ready
  have load {a : Word} {n : Nat} (h : UserSpan q.readable a n) := h.sees blind.readable
  have store {a : Word} {n : Nat} (h : UserSpan q.writable a n) := h.sees blind.writable
  refine ⟨⟨reply.1.pc.trans (hide_read (load entry.link.1)), reply.1.top, reply.1.kept,
    reply.1.tls, reply.1.direction⟩, fun j at_ => ?_⟩
  obtain rfl := CoreSha.Service.base_inj (entry.pc.symm.trans at_)
  obtain ⟨writes, effect⟩ := reply.2 k entry.pc
  have view : (hidden rs blank s).mem = hide rs blank s.mem := rfl
  have after : (hidden rs blank t).mem = hide rs blank t.mem := rfl
  have regs : (hidden rs blank s).regs = s.regs := rfl
  have out : (hidden rs blank t).regs = t.regs := rfl
  have own : Clear rs (s.regs 7) 104 := load entry.receiver.1
  refine ⟨same.changes (by cases k <;> exact writes), ?_⟩
  cases k <;> simp only [CoreSha.Service.effect, CoreSha.Service.needs, CoreSha.Source, view, after,
    regs, out] at effect needs ⊢
  case construct => exact effect.revealed own
  case write =>
    rw [hide_argument (load needs.1)] at effect
    exact ⟨effect.1.revealed own, effect.2⟩
  case finalize =>
    intro bytes prior
    rw [← effect bytes (prior.changes hide_changes own)]
    exact (hide_argument (len := 32) (store needs.1)).symm
  case reset => exact ⟨effect.1.revealed own, effect.2⟩
  case count => exact effect.revealed own
  case output =>
    obtain ⟨object, script⟩ := needs
    rw [hide_scriptData (load object.1), hide_scriptLength (load object.1)] at script
    rw [hide_outputBytes (load object.1) (load script.1)] at effect
    exact effect.revealed own

end BtcLean.Impl.ISA.X86
