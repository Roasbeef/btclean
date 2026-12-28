import BtcLean.Impl.ISA.X86.Chain.Disconnect.UndoNow

/-!
# A write of `DisconnectBlock` into its own frame

Checked claims:

* `Walk.writes`: such writes keep the state of the call and the undo data.
* `Walk.stored`: so does one write.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Spread Through Unused changes_frozen taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {V : CoinView p H} {r : Nat → Word}
  {v w ub : Word} {n cap c : Nat} {F₀ F : List (Word × Nat)} {coins : UtxoSet}
  {rows : List UndoRow} {whole : Nat → Nat → Prop} {m₀ m₁ m heap : Memory}

/-- Writes into ranges `S` of the stack that are apart from the header of the undo data keep
the state of the call. -/
theorem Walk.writes {S : List (Word × Nat)} (walk : Walk V r v F₀ m₀ c F coins m)
    (ground : Ground p H r F₀ m₀) (changes : Changes S m heap)
    (part : ∀ q ∈ S, Part q (disconnectStack r)) (head : ∀ q ∈ S, Apart q (r 4 - 392#64, 24))
    (undo : UndoNow p H (r 4 - 392#64) ub cap rows F whole m)
    (was : UndoData p H (r 4 - 392#64) ub cap rows m₁)
    (new : ∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g) :
    Walk V r v F₀ m₀ c F coins heap ∧ UndoNow p H (r 4 - 392#64) ub cap rows F whole heap ∧
      Frozen (user p) m heap := by
  have mine := walk.taken ground
  have away := walk.off ground
  have wide : ∀ q ∈ S, Part q (r 4 - 66072#64, 66080) := fun q mem =>
    (part q mem).trans (by unfold disconnectStack; region)
  have stack := ground.stack
  unfold disconnectStack at stack part
  have same : Frozen (user p) m heap := fun x fixed => changes x (outside_iff.mpr
    fun q mem hit => by
      obtain ⟨i, lt, eq⟩ := (part q mem x hit).offset
      exact fixed (eq ▸ stack.write.2 i lt))
  have first := Since.changes (H := H) changes fun q mem => taken_part mine (wide q mem)
  have off : ∀ q ∈ [] ++ S, ∀ g ∈ F, Apart q g := fun q mem g here => by
    rw [List.nil_append] at mem
    exact ((away g here).mono_right (wide q mem)).symm
  have step : Through H (V.room v) F S 0 m heap :=
    first.beside fun k here => V.room_after walk.view first same (by simp) off k here
  have inside : ∀ q ∈ S, Part q (disconnectStack r) := fun q mem => by
    unfold disconnectStack
    exact part q mem
  have grown : Spread H m F F := .refl
  refine ⟨?_, ?_, same⟩
  · have all := walk.step step grown (V.after walk.view first same (by simp) off) same inside
    rwa [Nat.add_zero] at all
  · exact undo.stack_step was (fun g mem => (Unused.apart (new g mem)
      (taken_part ground.taken (by unfold disconnectStack; region : Part (disconnectStack r)
        (r 4 - 66072#64, 66080)))).symm) step grown (taken_part mine (by region))
      (fun g here => (away g here).mono_right (by region)) inside head

/-- A write into a range `(w, n)` of the stack that is apart from the header of the undo data
keeps the state of the call. -/
theorem Walk.stored (walk : Walk V r v F₀ m₀ c F coins m) (ground : Ground p H r F₀ m₀)
    (changes : Changes [(w, n)] m heap)
    (part : Part (w, n) (disconnectStack r)) (head : Apart (w, n) (r 4 - 392#64, 24))
    (undo : UndoNow p H (r 4 - 392#64) ub cap rows F whole m)
    (was : UndoData p H (r 4 - 392#64) ub cap rows m₁)
    (new : ∀ g ∈ undoDataRanges ub cap rows, Unused H m₀ g) :
    Walk V r v F₀ m₀ c F coins heap ∧ UndoNow p H (r 4 - 392#64) ub cap rows F whole heap ∧
      Frozen (user p) m heap :=
  walk.writes ground changes (List.forall_mem_singleton.mpr part)
    (List.forall_mem_singleton.mpr head) undo was new

end BtcLean.Impl.ISA.X86.Chain
