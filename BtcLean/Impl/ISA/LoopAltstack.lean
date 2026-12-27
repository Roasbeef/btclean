import BtcLean.Impl.ISA.LoopAdvance
import BtcLean.Impl.ISA.ScriptStackEngine
import BtcLean.Impl.ISA.StackMoves

/-!
  # The altstack at the end of a script

  Step removes all items of the altstack at the end of a script. This module does
  not depend on the architecture.

  Checked claims:
  * The altstack is an object of the stack methods.
  * To remove its items keeps the inputs, the list of scripts and the fields for
    the witness program.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the altstack that DropN changes. -/
def altWords (pl : Place) : List (Word × Nat) := [(pl.vm + 328, 8), (pl.alt, 24 * 1000)]

variable {j : Job} {w : Turn} {m heap : Memory}

/-- The altstack as the object of a stack method. -/
theorem Primed.altObject {k d top : Nat} (h : Primed j w m)
    (deep : k + d ≤ w.a.depth) (fits : top ≤ k + w.a.top) (even : k % 8 = 0) :
    ∃ items, w.st.altStack = items.map Multisig.Item.bytes ∧
      ScriptStack.Owned j.p j.H (w.a.callee k d top) w.I (j.pl.vm + 320) j.pl.alt 1000 m ∧
      ScriptStack.Holds m (j.pl.vm + 320) j.pl.alt 1000 items := by
  have e := h.holds.engine
  obtain ⟨items, eq, st⟩ := h.holds.altStack
  have own (i : Nat) {q : Word × Nat}
      (at_ : (cells j.pl w.conds w.room j.ctx.sigVersion)[i]? = some q) :
      GoOwned j.p j.H (w.a.callee k d top) w.I q.1 q.2 m :=
    (h.holds.owned q (List.mem_of_getElem? at_)).callee h.frame deep fits
  have fixed3 : Span w.I (j.pl.vm + 304) 24 := e.fixed (j.pl.vm + 304, 24) (by simp [fixedWords])
  have fixed4 : Span w.I (j.pl.vm + 336) 16 := e.fixed (j.pl.vm + 336, 16) (by simp [fixedWords])
  have one : Span w.I (j.pl.vm + 320) 8 := by
    have := fixed3.field 16 8 (by decide)
    rwa [BitVec.add_assoc] at this
  have two : Span w.I (j.pl.vm + 320 + 16) 8 := by
    have := fixed4.field 0 8 (by decide)
    rw [BitVec.add_assoc] at this ⊢
    exact this
  have cap : j.pl.vm + 320 + 16 = j.pl.vm + 336 := by rw [BitVec.add_assoc]; rfl
  have count : j.pl.vm + 328 = j.pl.vm + 320 + 8 := by rw [BitVec.add_assoc]; rfl
  refine ⟨items, eq, ?_, .ofStacked st count e.alt.1 (by rw [cap]; exact e.alt.2)⟩
  refine .ofParts (h.frame.callee deep fits even) (e.read.field 320 24 (by decide))
    (e.write.field 320 24 (by decide)) ⟨one, two⟩ count (own 2 rfl) (own 6 rfl) ?_ ⟨?_, e.lined.2.2⟩
    (by decide)
  · have := List.pairwise_iff_getElem.mp h.holds.apart 2 6 (by simp [cells, openWords])
      (by simp [cells, openWords]) (by decide)
    exact Apart.reads (n := 8) this
  · have := e.lined.1
    rw [BitVec.toNat_add]
    simp
    omega

/-- All items go. -/
theorem drops_all {α : Type} (xs : List α) : StackMoves.drops xs.length xs = some [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- The two indices of the engine belong to words that only the loop writes. -/
theorem Primed.index_own (h : Primed j w m) :
    GoOwned j.p j.H w.a w.I (j.pl.vm + 152) 8 m ∧ GoOwned j.p j.H w.a w.I (j.pl.vm + 160) 8 m := by
  have whole := h.holds.still (j.pl.vm + 128, 40) (.head _)
  have one := owned_part whole (off := 24) (k := 8) (show 24 + 8 ≤ 40 by decide)
  have two := owned_part whole (off := 32) (k := 8) (show 32 + 8 ≤ 40 by decide)
  rw [BitVec.add_assoc] at one two
  exact ⟨one, two⟩

/-- The loop owns the words that change in the default case. -/
theorem Primed.advance_own (h : Primed j w m) :
    ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 m := by
  intro q mem
  simp only [advanceWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have := owned_part (h.holds.still (j.pl.vm + 128, 40) (.head _)) (off := 24) (k := 16)
      (show 24 + 16 ≤ 40 by decide)
    rwa [BitVec.add_assoc] at this
  · exact h.holds.still (j.pl.vm + 176, 112) (.tail _ (.head _))
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 0) rfl)
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 2) rfl)
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 4) rfl)
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 6) rfl)

/-- Clearing the altstack keeps the inputs, the list of scripts with the index,
and the witness program. -/
theorem Primed.alt_kept {cost : Nat} (h : Primed j w m)
    (spent : GoSpent j.H w.a.sp (altWords j.pl) cost m heap) :
    (∀ x, w.I x → heap x = m x) ∧ (∀ x, Hits (j.pl.vm + 128, 40) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := by
  have fits := h.holds.engine.read.1
  have wide : GoSpent j.H w.a.sp (advanceWords j.pl) cost m heap := spent.wider (fun q mem => by
    simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]) le_rfl
  refine ⟨(h.stretch (turn_spent (advance_turn wide))).1, ?_, (h.turn_kept (advance_turn wide)).2⟩
  refine h.kept_apart spent (.inl (.head _)) fun q mem => ?_
  simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact field_apart fits 128 40 328 8 (by decide) (by decide)
  · exact h.holds.clear _ (.head _) _ (List.mem_of_getElem? (i := 6) rfl)

end BtcLean.Impl.ISA.Loop
