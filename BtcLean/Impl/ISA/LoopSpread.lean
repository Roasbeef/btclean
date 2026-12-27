import BtcLean.Impl.ISA.LoopAdvance

/-!
  # Changes outside of the words of btcd's loop

  verifyWitnessProgram can write a row behind the last script of the list. The loop
  does not know this row. This module says what the loop keeps if such a range
  changes too. It does not depend on the architecture.

  Checked claims:
  * The inputs, the frame, the slice of the conditionals and the fields for the
    witness program survive.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine owns some ranges that are apart from all words of the loop. -/
def Extra (j : Job) (w : Turn) (ex : List (Word × Nat)) (m : Memory) : Prop :=
  ∀ r ∈ ex, GoOwned j.p j.H w.a w.I r.1 r.2 m ∧
    ∀ q, q ∈ stillWords j.pl.vm ∨ q ∈ cells j.pl w.conds w.room j.ctx.sigVersion → Apart r q

variable {j : Job} {w : Turn} {m heap : Memory} {cost : Nat} {ex : List (Word × Nat)}

/-- No range is always fine. -/
theorem Extra.none : Extra j w [] m := nofun

/-- The words that may change between two scripts belong to the loop. -/
theorem turn_stretch {r : Word × Nat} (mem : r ∈ turnWords j.pl) : r ∈ stretchWords j w := by
  simp only [turnWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stretchWords, stillWords, cells, openWords]

/-- What survives changes between two scripts and changes of other ranges. -/
theorem Primed.spread (h : Primed j w m) (E : Extra j w ex m)
    (s : GoSpent j.H w.a.sp (ex ++ turnWords j.pl) cost m heap) :
    (∀ x, w.I x → heap x = m x) ∧ GoFrame j.p j.H w.a w.g w.I heap heap ∧
      (∀ x, Hits (j.pl.vm + 352, 24) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := by
  have top : 16 ≤ w.a.top := h.area.2
  have spare : ∀ x, w.I x → Outside (ex ++ turnWords j.pl) x := fun x mem r one => by
    rcases List.mem_append.mp one with one | one
    · exact (E r one).1.apart x mem
    rcases List.mem_append.mp (turn_stretch (w := w) one) with one | one
    · rcases List.mem_cons.mp one with rfl | one
      · exact h.frame.held.off_high (h.frame.off x mem) (by omega)
      · exact (h.holds.still r one).apart x mem
    · exact (h.holds.owned r one).apart x mem
  have away {q : Word × Nat} (mem : q ∈ stillWords j.pl.vm ∨
      q ∈ cells j.pl w.conds w.room j.ctx.sigVersion) (rest : ∀ r ∈ turnWords j.pl, Apart q r) :
      ∀ r ∈ ex ++ turnWords j.pl, Apart q r := fun r one =>
    (List.mem_append.mp one).elim (fun one => ((E r one).2 q mem).symm) (rest r)
  have one : (j.pl.vm + 352, 24) ∈ cells j.pl w.conds w.room j.ctx.sigVersion := by
    simp [cells, openWords]
  exact ⟨fun x mem => s.kept x (h.frame.safe x mem) (spare x mem), (s.frame h.frame spare).rebase,
    h.kept_apart s (.inr one) (away (.inr one) h.turn_apart.1),
    h.fields_kept s fun r mem => (List.mem_append.mp mem).elim (fun one =>
      h.fields_apart (E r one).1 fun q still => ((E r one).2 q (.inl still)).symm)
      (h.turn_apart.2 r)⟩

end BtcLean.Impl.ISA.Loop
