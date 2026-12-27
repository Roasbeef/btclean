import BtcLean.Impl.ISA.RV64.CoreContained
import BtcLean.Impl.ISA.RV64.ShaRevealed

/-!
  # The hash functions behind the view of a caller

  A caller that cannot reach some ranges calls a hash function. Its contract
  speaks about the view without these ranges. The hash function works on the
  full memory.

  Checked claims:
  * The contract on the full memory answers each such call. The reply meets the
    contract on the view and leaves the ranges alone. This holds for the
    functions that hash or copy and for SHA-1 and RIPEMD-160.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Core (hide_argument hide_outputBytes hide_scriptData hide_scriptLength reveal_changes)

variable {q p : Permissions} {rs : List (Word × Nat)} {blank m : Memory} {s t : State}
  {base : Word} {code : Array (BitVec 8)}

/-- Code that the view shows is in the full memory. -/
private theorem text_whole (blind : q.Blind rs) (le : q.Within p)
    (h : Mapped base code (hide rs blank m) ∧ TextAccess q base code.size) :
    Mapped base code m ∧ TextAccess p base code.size :=
  ⟨fun j lt => (hide_changes _ (blind.executable _ (h.2.2.2 j lt))).symm.trans (h.1 j lt),
    h.2.1, h.2.2.mono le.1⟩

/-- A call that the view admits is admitted on the full memory. -/
theorem CoreSha.ready_whole (blind : q.Blind rs) (le : q.Within p)
    (ready : (CoreSha.library q).ready (hidden rs blank s)) : (CoreSha.library p).ready s := by
  obtain ⟨k, entry, needs⟩ := ready
  have load {a : Word} {n : Nat} (h : Span q.readable a n) : Span p.readable a n := h.mono le.2.1
  have store {a : Word} {n : Nat} (h : Span q.writable a n) : Span p.writable a n := h.mono le.2.2
  have source {a : Word} {k n : Nat} (h : CoreSha.Source q s a k n) : CoreSha.Source p s a k n :=
    ⟨load h.1, h.2⟩
  have receiver (h : CoreSha.Receiver q s) : CoreSha.Receiver p s :=
    ⟨h.1, load h.2.1, store h.2.2.1, h.2.2.2⟩
  refine ⟨k, ⟨entry.pc, text_whole blind le entry.text, entry.aligned, entry.link,
    load entry.scratch.1, store entry.scratch.2⟩, ?_⟩
  cases k
  case construct => exact receiver needs
  case write => exact ⟨receiver needs.1, source needs.2⟩
  case finalize => exact ⟨receiver needs.1, store needs.2.1, needs.2.2⟩
  case reset => exact receiver needs
  case count => exact receiver needs
  case output =>
    obtain ⟨own, aligned, object, script⟩ := needs
    have seen := object.1.sees blind.readable
    rw [show (hidden rs blank s).mem = hide rs blank s.mem from rfl, hide_scriptData seen,
      hide_scriptLength seen] at script
    exact ⟨receiver own, aligned, source object, source script⟩
  case copy => exact ⟨store needs.1, needs.2.1, source needs.2.2⟩
  case fill => exact ⟨store needs.1, needs.2⟩

/-- A reply on the full memory is a reply on the view. -/
private theorem sha_concealed (blind : q.Blind rs)
    (ready : (CoreSha.library q).ready (hidden rs blank s))
    (reply : (CoreSha.library q).reply s t) :
    (CoreSha.library q).reply (hidden rs blank s) (hidden rs blank t) := by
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
  have absorbed {a : Word} {input : List UInt8} (gap : Clear rs a 104)
      (h : Core.Sha.Absorbed s.mem t.mem a input) :
      Core.Sha.Absorbed (hide rs blank s.mem) (hide rs blank t.mem) a input :=
    fun bytes prior fits => (h bytes (prior.revealed gap) fits).changes hide_changes gap
  refine ⟨by cases k <;> exact Changes.hidden writes, ?_⟩
  cases k <;> simp only [CoreSha.Service.effect, CoreSha.Service.needs, CoreSha.Receiver,
    CoreSha.Source, view, after, regs, out] at effect needs ⊢
  case construct => exact effect.changes hide_changes (load needs.2.1)
  case write =>
    rw [hide_argument (load needs.2.1)]
    exact ⟨absorbed (load needs.1.2.1) effect.1, effect.2⟩
  case finalize =>
    intro bytes prior
    rw [← effect bytes (prior.revealed (load needs.1.2.1))]
    exact hide_argument (len := 32) (store needs.2.1)
  case reset => exact ⟨effect.1.changes hide_changes (load needs.2.1), effect.2⟩
  case count => exact absorbed (load needs.2.1) effect
  case output =>
    obtain ⟨⟨-, own, -⟩, -, object, script⟩ := needs
    rw [hide_scriptData (load object.1), hide_scriptLength (load object.1)] at script
    rw [hide_outputBytes (load object.1) (load script.1)]
    exact absorbed (load own) effect
  case copy =>
    rw [hide_argument (store needs.1), hide_argument (load needs.2.2.1)]
    exact effect
  case fill =>
    rw [hide_argument (store needs.1)]
    exact effect

/-- The functions that hash or copy answer a caller that sees only the view. -/
theorem CoreSha.behind (blind : q.Blind rs) (le : q.Within p) :
    Behind q rs blank (CoreSha.library q) (CoreSha.library p) := fun _ ready =>
  ⟨ready_whole blind le ready, library_replies (ready_whole blind le ready), fun _ reply =>
    ⟨sha_concealed blind ready reply,
      Wide.sha_contained _ _ (ready_whole blind ⟨fun _ => id, fun _ => id, fun _ => id⟩ ready)
        reply⟩⟩

/-- A call of SHA-1 or RIPEMD-160 that the view admits is admitted on the full
memory. -/
theorem CoreShortHash.ready_whole (blind : q.Blind rs) (le : q.Within p)
    (ready : (CoreShortHash.library q).ready (hidden rs blank s)) :
    (CoreShortHash.library p).ready s := by
  obtain ⟨k, h, at_, text, stack, aligned, read, write, needs⟩ := ready
  have load {a : Word} {n : Nat} (h : Usable q.readable s a n) : Usable p.readable s a n :=
    ⟨h.1.mono le.2.1, h.2⟩
  have store {a : Word} {n : Nat} (h : Usable q.writable s a n) : Usable p.writable s a n :=
    ⟨h.1.mono le.2.2, h.2⟩
  refine ⟨k, h, at_, text_whole blind le text, ⟨stack.1, stack.2.1, stack.2.2.1.mono le.2.1,
    stack.2.2.2.mono le.2.2⟩, aligned, load read, store write, ?_⟩
  cases k
  case construct => exact needs
  case write => exact ⟨needs.1.changes reveal_changes (read.1.sees blind.readable), load needs.2.1,
    needs.2.2⟩
  case finalize => exact ⟨store needs.1, needs.2⟩

/-- A reply on the full memory is a reply on the view. -/
private theorem short_concealed (blind : q.Blind rs)
    (ready : (CoreShortHash.library q).ready (hidden rs blank s))
    (reply : (CoreShortHash.library q).reply s t) :
    (CoreShortHash.library q).reply (hidden rs blank s) (hidden rs blank t) := by
  obtain ⟨k, h, at_, -, -, -, read, -, needs⟩ := ready
  refine ⟨⟨reply.1.pc, reply.1.top, reply.1.kept⟩, fun j g start => ?_⟩
  obtain ⟨rfl, rfl⟩ := CoreShortHash.Service.base_inj (at_.symm.trans start)
  obtain ⟨writes, effect⟩ := reply.2 k h at_
  have own : Clear rs (s.regs 10) 96 := read.1.sees blind.readable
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

/-- SHA-1 and RIPEMD-160 answer a caller that sees only the view. -/
theorem CoreShortHash.behind (blind : q.Blind rs) (le : q.Within p) :
    Behind q rs blank (CoreShortHash.library q) (CoreShortHash.library p) := fun _ ready =>
  ⟨ready_whole blind le ready, library_replies (ready_whole blind le ready), fun _ reply =>
    ⟨short_concealed blind ready reply,
      Wide.short_contained _ _ (ready_whole blind ⟨fun _ => id, fun _ => id, fun _ => id⟩ ready)
        reply⟩⟩

end BtcLean.Impl.ISA.RV64
