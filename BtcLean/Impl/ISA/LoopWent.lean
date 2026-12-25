import BtcLean.Impl.ISA.LoopReady

/-!
  # The way from one place between two opcodes to a later one

  Checked claims:
  * Two stretches of btcd's loop in a row are one stretch.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words that Step changes besides the cells of the opcodes: its argument
slot and the words of the engine that no opcode changes. -/
def loopWords (sp vm : Word) : List (Word × Nat) := (sp + word 8, 8) :: stillWords vm

/-- btcd's loop came from the place `w` with the memory `m` to the place `w'`
with the memory `heap`. New inputs and a new array of open conditionals were
free memory before. -/
structure Went (j : Job) (w w' : Turn) (cost : Nat) (m heap : Memory) : Prop where
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp
    (loopWords w.a.sp j.pl.vm ++ cells j.pl w.conds w.room j.ctx.sigVersion) cost m heap
  /-- The stack and the goroutine are the same. -/
  same : w'.a = w.a ∧ w'.g = w.g ∧ w'.spare = w.spare
  /-- Inputs stay inputs, and new ones were free. -/
  inputs : ∀ x, w'.I x ↔ w.I x ∨ (w'.I x ∧ ¬j.H.live m x)
  /-- The array of the open conditionals is the old one or a new one. -/
  place : (w'.conds = w.conds ∧ w'.room = w.room) ∨
    ∀ i < 8 * w'.room, ¬j.H.live m (w'.conds + word i)

variable {j : Job} {w w' w'' : Turn} {cost more : Nat} {m heap out : Memory}

/-- Nothing happens without a step. -/
theorem Went.refl : Went j w w 0 m m where
  spent := .refl
  same := ⟨rfl, rfl, rfl⟩
  inputs _ := ⟨.inl, fun h => h.elim id And.left⟩
  place := .inl ⟨rfl, rfl⟩

/-- Two stretches in a row. -/
theorem Went.trans (h : Went j w w' cost m heap) (l : Went j w' w'' more heap out) :
    Went j w w'' (cost + more) m out where
  spent := by
    refine ⟨h.spent.grown.trans l.spent.grown, fun x safe away => ?_⟩
    refine (l.spent.kept x ?_ fun r mem => ?_).trans (h.spent.kept x safe away)
    · rw [h.same.1]
      exact safe.grown h.spent.grown
    · rw [h.same.1] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact away r (List.mem_append_left _ mem)
      by_cases mine : r ∈ cells j.pl w.conds w.room j.ctx.sigVersion
      · exact away r (List.mem_append_right _ mine)
      obtain rfl : r = (w'.conds, 8 * w'.room) := by
        simp only [cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem mine
        tauto
      have free := h.place.resolve_left fun ⟨eq, eq'⟩ => mine (by
        rw [eq, eq']
        simp [cells])
      by_contra! inside
      obtain ⟨i, lt, eq⟩ := Hits.offset (r := (w'.conds, 8 * w'.room)) inside
      exact free i lt (eq ▸ safe.live)
  same := ⟨l.same.1.trans h.same.1, l.same.2.1.trans h.same.2.1, l.same.2.2.trans h.same.2.2⟩
  inputs x := by
    refine ⟨fun mem => ?_, fun h' => h'.elim (fun old => ?_) And.left⟩
    · rcases (l.inputs x).mp mem with old | ⟨new, free⟩
      · exact ((h.inputs x).mp old).imp_right fun ⟨_, free⟩ => ⟨mem, free⟩
      · exact .inr ⟨mem, fun live => free (h.spent.grown.live x live)⟩
    · exact (l.inputs x).mpr (.inl ((h.inputs x).mpr (.inl old)))
  place := by
    rcases l.place with ⟨eq, eq'⟩ | free
    · rw [eq, eq']
      exact h.place
    · exact .inr fun i lt live => free i lt (h.spent.grown.live _ live)

end BtcLean.Impl.ISA.Loop
