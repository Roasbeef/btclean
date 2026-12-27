import BtcLean.Impl.ISA.X86.ShaRevealed
import BtcLean.Impl.ISA.X86.CoreShortHashLibrary

/-!
  # The hash functions behind the view of a caller on x86-64

  A caller that cannot reach some ranges calls a hash function. Its contract
  speaks about the view without these ranges. The hash function works on the
  full memory.

  Checked claims:
  * The contract on the full memory answers each such call. The reply meets the
    contract on the view and leaves the ranges alone. This holds for the
    functions that hash and for SHA-1 and RIPEMD-160.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core (hide_argument hide_outputBytes hide_scriptData hide_scriptLength reveal_changes)

variable {q p : Permissions} {rs : List (Word × Nat)} {blank m heap : Memory} {s t : State}
  {base : Word} {code : Array (BitVec 8)}

/-- Code that the view shows is in the full memory. -/
private theorem text_whole (blind : q.Blind rs) (le : q.Within p)
    (h : Mapped base code (hide rs blank m) ∧ UserSpan q.executable base code.size) :
    Mapped base code m ∧ UserSpan p.executable base code.size :=
  ⟨fun j lt => (hide_changes _ (blind.executable _ (h.2.2 j lt).2)).symm.trans (h.1 j lt),
    h.2.mono le.1⟩

/-- Changes of writable ranges. -/
private theorem unwritten {ws : List (Word × Nat)} (h : Changes ws m heap)
    (own : ∀ r ∈ ws, UserSpan q.writable r.1 r.2) : q.Unwritten m heap := by
  refine fun x fixed => h x fun r mem => Nat.not_lt.mp fun hit => fixed ?_
  have at_ : r.1 + BitVec.ofNat 64 (x - r.1).toNat = x := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact at_ ▸ ((own r mem).2 _ hit).2

/-- A call that the view admits is admitted on the full memory. -/
theorem CoreSha.ready_whole (blind : q.Blind rs) (le : q.Within p)
    (ready : (CoreSha.library q).ready (hidden rs blank s)) : (CoreSha.library p).ready s := by
  obtain ⟨k, entry, needs⟩ := ready
  have load {a : Word} {n : Nat} (h : UserSpan q.readable a n) : UserSpan p.readable a n :=
    h.mono le.2.1
  have store {a : Word} {n : Nat} (h : UserSpan q.writable a n) : UserSpan p.writable a n :=
    h.mono le.2.2
  have source {a : Word} {n : Nat} (h : CoreSha.Source q s a n) : CoreSha.Source p s a n :=
    ⟨load h.1, h.2⟩
  refine ⟨k, ⟨entry.pc, text_whole blind le entry.text, entry.aligned, ⟨load entry.link.1, ?_⟩,
    entry.direction, ⟨load entry.scratch.1, store entry.scratch.2⟩,
    ⟨load entry.receiver.1, store entry.receiver.2.1, entry.receiver.2.2⟩⟩, ?_⟩
  · have same : readLE (hide rs blank s.mem) (s.regs 4) 8 = readLE s.mem (s.regs 4) 8 :=
      hide_read (entry.link.1.sees blind.readable)
    exact same ▸ entry.link.2
  cases k
  case write => exact source needs
  case finalize => exact ⟨store needs.1, needs.2⟩
  case output =>
    obtain ⟨object, script⟩ := needs
    have seen := object.1.sees blind.readable
    rw [show (hidden rs blank s).mem = hide rs blank s.mem from rfl, hide_scriptData seen,
      hide_scriptLength seen] at script
    exact ⟨source object, source script⟩
  all_goals exact trivial

/-- The functions that hash answer a caller that sees only the view. -/
theorem CoreSha.behind (blind : q.Blind rs) (le : q.Within p) :
    Behind q rs blank (CoreSha.library q) (CoreSha.library p) := by
  intro s ready
  have whole := CoreSha.ready_whole blind le ready
  refine ⟨whole, library_replies whole, fun t reply => ?_⟩
  obtain ⟨k, entry, needs⟩ := ready
  have load {a : Word} {n : Nat} (h : UserSpan q.readable a n) := h.sees blind.readable
  have store {a : Word} {n : Nat} (h : UserSpan q.writable a n) := h.sees blind.writable
  obtain ⟨writes, effect⟩ := reply.2 k entry.pc
  have own : Clear rs (s.regs 7) 104 := load entry.receiver.1
  refine ⟨⟨⟨reply.1.pc.trans (hide_read (load entry.link.1)).symm, reply.1.top, reply.1.kept,
    reply.1.tls, reply.1.direction⟩, fun j at_ => ?_⟩, unwritten writes ?_⟩
  · obtain rfl := CoreSha.Service.base_inj (entry.pc.symm.trans at_)
    have view : (hidden rs blank s).mem = hide rs blank s.mem := rfl
    have after : (hidden rs blank t).mem = hide rs blank t.mem := rfl
    have regs : (hidden rs blank s).regs = s.regs := rfl
    have out : (hidden rs blank t).regs = t.regs := rfl
    have absorbed {input : List UInt8} (h : Core.Sha.Absorbed s.mem t.mem (s.regs 7) input) :
        Core.Sha.Absorbed (hide rs blank s.mem) (hide rs blank t.mem) (s.regs 7) input :=
      fun bytes prior fits => (h bytes (prior.revealed own) fits).changes hide_changes own
    refine ⟨by cases k <;> exact Changes.hidden writes, ?_⟩
    cases k <;> simp only [CoreSha.Service.effect, CoreSha.Service.needs, CoreSha.Source, view,
      after, regs, out] at effect needs ⊢
    case construct => exact effect.changes hide_changes own
    case write =>
      rw [hide_argument (load needs.1)]
      exact ⟨absorbed effect.1, effect.2⟩
    case finalize =>
      intro bytes prior
      rw [← effect bytes (prior.revealed own)]
      exact hide_argument (len := 32) (store needs.1)
    case reset => exact ⟨effect.1.changes hide_changes own, effect.2⟩
    case count => exact absorbed effect
    case output =>
      obtain ⟨object, script⟩ := needs
      rw [hide_scriptData (load object.1), hide_scriptLength (load object.1)] at script
      rw [hide_outputBytes (load object.1) (load script.1)]
      exact absorbed effect
  · have stack := entry.scratch.2
    have object := entry.receiver.2.1
    cases k <;> simp only [CoreSha.Service.writes, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    case finalize => exact ⟨stack, object, needs.1⟩
    all_goals exact ⟨stack, object⟩

/-- A call of SHA-1 or RIPEMD-160 that the view admits is admitted on the full
memory. -/
theorem CoreShortHash.ready_whole (blind : q.Blind rs) (le : q.Within p)
    (ready : (CoreShortHash.library q).ready (hidden rs blank s)) :
    (CoreShortHash.library p).ready s := by
  obtain ⟨k, h, at_, entry, text, read, write, needs⟩ := ready
  have load {a : Word} {n : Nat} (h : Usable q.readable s a n) : Usable p.readable s a n :=
    ⟨h.1.mono le.2.1, h.2⟩
  have store {a : Word} {n : Nat} (h : Usable q.writable s a n) : Usable p.writable s a n :=
    ⟨h.1.mono le.2.2, h.2⟩
  refine ⟨k, h, at_, ⟨entry.aligned, ⟨entry.link.1.mono le.2.1, ?_⟩, entry.direction,
    entry.scratch.1.mono le.2.1, entry.scratch.2.mono le.2.2⟩, text_whole blind le text, load read,
    store write, ?_⟩
  · have same : readLE (hide rs blank s.mem) (s.regs 4) 8 = readLE s.mem (s.regs 4) 8 :=
      hide_read (entry.link.1.sees blind.readable)
    exact same ▸ entry.link.2
  cases k
  case construct => exact needs
  case write => exact ⟨needs.1.changes reveal_changes (read.1.sees blind.readable), load needs.2.1,
    needs.2.2⟩
  case finalize => exact ⟨store needs.1, needs.2⟩

/-- SHA-1 and RIPEMD-160 answer a caller that sees only the view. -/
theorem CoreShortHash.behind (blind : q.Blind rs) (le : q.Within p) :
    Behind q rs blank (CoreShortHash.library q) (CoreShortHash.library p) := by
  intro s ready
  have whole := CoreShortHash.ready_whole blind le ready
  refine ⟨whole, library_replies whole, fun t reply => ?_⟩
  obtain ⟨k, h, at_, entry, -, read, write, needs⟩ := ready
  obtain ⟨writes, effect⟩ := reply.2 k h at_
  have own : Clear rs (s.regs 7) 96 := read.1.sees blind.readable
  refine ⟨⟨⟨reply.1.pc.trans (hide_read (entry.link.1.sees blind.readable)).symm, reply.1.top,
    reply.1.kept, reply.1.tls, reply.1.direction⟩, fun j g start => ?_⟩, unwritten writes ?_⟩
  · obtain ⟨rfl, rfl⟩ := CoreShortHash.Service.base_inj (at_.symm.trans start)
    refine ⟨by cases k <;> exact Changes.hidden writes, ?_⟩
    cases k
    case construct => exact effect.changes hide_changes own
    case write =>
      refine ⟨?_, effect.2⟩
      rw [show ShaReply.argument (hidden rs blank s).mem _ _ = _ from
        hide_argument (needs.2.1.1.sees blind.readable)]
      exact effect.1.changes hide_changes own
    case finalize =>
      intro msg held
      exact (hide_argument (len := 20) (needs.1.1.sees blind.writable)).trans
        (effect msg (held.changes reveal_changes own))
  · cases k <;> simp only [CoreShortHash.Service.writes, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    case finalize => exact ⟨entry.scratch.2, write.1, needs.1.1⟩
    all_goals exact ⟨entry.scratch.2, write.1⟩

end BtcLean.Impl.ISA.X86
