import BtcLean.Impl.ISA.Core.ShaHiding
import BtcLean.Impl.ISA.RV64.Blind
import BtcLean.Impl.ISA.RV64.CompareLibrary
import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # Hashing and comparing behind the view of a caller

  A caller that cannot reach some ranges calls a function that hashes, copies
  or compares. The function works on the full memory. The caller's contract
  speaks about the view without these ranges.

  Checked claims:
  * If the reply meets the contract on the view, it also meets the contract on
    the full memory.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Core (hide_argument hide_outputBytes hide_scriptData hide_scriptLength)

variable {q p : Permissions} {rs : List (Word × Nat)} {blank : Memory} {s t : State}

/-- The functions that hash or copy. -/
theorem CoreSha.revealed (blind : q.Blind rs) (same : Same rs s.mem t.mem)
    (ready : (CoreSha.library q).ready (hidden rs blank s))
    (reply : (CoreSha.library q).reply (hidden rs blank s) (hidden rs blank t)) :
    (CoreSha.library p).reply s t := by
  obtain ⟨k, entry, needs⟩ := ready
  refine ⟨⟨reply.1.pc, reply.1.top, reply.1.kept⟩, fun j at_ => ?_⟩
  obtain rfl := CoreSha.Service.base_inj (entry.pc.symm.trans at_)
  obtain ⟨writes, effect⟩ := reply.2 k entry.pc
  have load {a : Word} {n : Nat} (h : Span q.readable a n) := h.sees blind.readable
  have store {a : Word} {n : Nat} (h : Span q.writable a n) := h.sees blind.writable
  have view : (hidden rs blank s).mem = hide rs blank s.mem := rfl
  have after : (hidden rs blank t).mem = hide rs blank t.mem := rfl
  have regs : (hidden rs blank s).regs = s.regs := rfl
  have out : (hidden rs blank t).regs = t.regs := rfl
  refine ⟨same.changes (by cases k <;> exact writes), ?_⟩
  cases k <;> simp only [CoreSha.Service.effect, CoreSha.Service.needs, CoreSha.Receiver,
    CoreSha.Source, view, after, regs, out] at effect needs ⊢
  case construct => exact effect.revealed (load needs.2.1)
  case write =>
    rw [hide_argument (load needs.2.1)] at effect
    exact ⟨effect.1.revealed (load needs.1.2.1), effect.2⟩
  case finalize =>
    intro bytes prior
    rw [← effect bytes (prior.changes hide_changes (load needs.1.2.1))]
    exact (hide_argument (len := 32) (store needs.2.1)).symm
  case reset => exact ⟨effect.1.revealed (load needs.2.1), effect.2⟩
  case count => exact effect.revealed (load needs.2.1)
  case output =>
    obtain ⟨⟨-, own, -⟩, -, object, script⟩ := needs
    rw [hide_scriptData (load object.1), hide_scriptLength (load object.1)] at script
    rw [hide_outputBytes (load object.1) (load script.1)] at effect
    exact effect.revealed (load own)
  case copy =>
    rw [hide_argument (store needs.1), hide_argument (load needs.2.2.1)] at effect
    exact effect
  case fill =>
    rw [hide_argument (store needs.1)] at effect
    exact effect

/-- The function that compares two ranges. -/
theorem Compare.revealed (blind : q.Blind rs) (same : Same rs s.mem t.mem)
    (ready : (compareLibrary q).ready (hidden rs blank s))
    (reply : (compareLibrary q).reply (hidden rs blank s) (hidden rs blank t)) :
    (Compare.library p).reply s t := by
  obtain ⟨back, writes, answer, wide⟩ := reply
  obtain ⟨-, -, left, right, -⟩ := ready
  refine ⟨⟨back.pc, back.top, back.kept⟩, same.changes writes, ?_, wide⟩
  have load {a : Word} {n : Nat} (h : Span q.readable a n) :
      Core.Memcmp.bytes (hide rs blank s.mem) a n = Core.Memcmp.bytes s.mem a n :=
    List.ofFn_inj.mpr (funext fun i => congrArg _ (hide_changes.byte
      (h.sees blind.readable) i.isLt))
  change Core.Memcmp.Result (Core.Memcmp.bytes (hide rs blank s.mem) _ _)
    (Core.Memcmp.bytes (hide rs blank s.mem) _ _) _ at answer
  rwa [load left, load right] at answer

end BtcLean.Impl.ISA.RV64
