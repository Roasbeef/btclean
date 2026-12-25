import BtcLean.Impl.ISA.LoopLanded

/-!
  # What survives a stretch of btcd's loop

  Between two calls of Step many opcodes can run. They change only the words of
  the loop, the cells of the opcodes and new heap objects. This module does
  not depend on the architecture.

  Checked claims:
  * The inputs and the caller's words above the argument slot of Step keep their
    values.
  * A stretch that ends with an error extends the stretch before it.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words that a stretch of the loop may change, besides new objects. -/
def stretchWords (j : Job) (w : Turn) : List (Word × Nat) :=
  loopWords w.a.sp j.pl.vm ++ cells j.pl w.conds w.room j.ctx.sigVersion

variable {j : Job} {w w' : Turn} {cost more off n : Nat} {m heap out : Memory}

/-- A stretch keeps the inputs and the frame. -/
theorem Ready.stretch (h : Ready j w m) (s : GoSpent j.H w.a.sp (stretchWords j w) cost m heap) :
    (∀ x, w.I x → heap x = m x) ∧ GoFrame j.p j.H w.a w.g w.I heap heap := by
  have top : 16 ≤ w.a.top := h.area.2
  have spare : ∀ x, w.I x → Outside (stretchWords j w) x := fun x mem r one => by
    rcases List.mem_append.mp one with one | one
    · rcases List.mem_cons.mp one with rfl | one
      · exact h.frame.held.off_high (h.frame.off x mem) (by omega)
      · exact (h.holds.still r one).apart x mem
    · exact (h.holds.owned r one).apart x mem
  exact ⟨fun x mem => s.kept x (h.frame.safe x mem) (spare x mem), (s.frame h.frame spare).rebase⟩

/-- It keeps the words of the caller, except for the argument slot of Step. -/
theorem Ready.stretch_word (h : Ready j w m)
    (s : GoSpent j.H w.a.sp (stretchWords j w) cost m heap) (place : off + n ≤ 8 ∨ 16 ≤ off)
    (high : off + n ≤ w.a.top) : readLE heap (w.a.sp + word off) n =
      readLE m (w.a.sp + word off) n := by
  refine s.read (h.frame.slot high) fun r mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact h.frame.clear (by omega) high (by have := h.area.2; omega)
    · exact ((h.holds.still r mem).frame h.frame high).flip
  · exact ((h.holds.owned r mem).frame h.frame high).flip

/-- The changes after a stretch belong to the longer stretch. -/
theorem Went.spent_trans (h : Went j w w' cost m heap)
    (l : GoSpent j.H w'.a.sp (stretchWords j w') more heap out) :
    GoSpent j.H w.a.sp (stretchWords j w) (cost + more) m out :=
  (h.trans (w'' := w') ⟨l, ⟨rfl, rfl, rfl⟩, fun _ => ⟨.inl, fun h => h.elim id And.left⟩,
    .inl ⟨rfl, rfl⟩⟩).spent

end BtcLean.Impl.ISA.Loop
