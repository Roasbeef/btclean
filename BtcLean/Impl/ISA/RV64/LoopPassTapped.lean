import BtcLean.Impl.ISA.RV64.LoopClear
import BtcLean.Impl.ISA.RV64.LoopPassing
import BtcLean.Impl.ISA.RV64.LoopTapped

/-!
  # Step before a tapscript on RV64

  Checked claims:
  * After the script that leaves a Taproot program, the facts of Step also hold with
    any pointer to Taproot data in the engine.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {w : Turn} {m heap : Memory} {link back o : Word} {n cost : Nat}
  {rs : List (Word × Nat)}

/-- The words of the engine that Step still needs are not the pointer. -/
theorem Passing.tapped (h : Passing j w back link n rs cost m heap)
    (old : j.ctx.sigVersion ≠ .tapscript) (table : j.pl.table.toNat % 8 = 0)
    (done : w.pos = j.ctx.script.length) :
    Passing (j.tapped o) w back link n rs cost (tapped j.pl.vm o m) (tapped j.pl.vm o heap) := by
  have R := h.ready
  have own := (R.tap_own (j := j.under 256)).after h.spent.grown
  have step : GoSpent j.H w.a.sp [(j.pl.vm + 424, 8)] 0 heap (Loop.tapped j.pl.vm o heap) :=
    GoSpent.store own (.head _) storeLE_changes
  have low : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: [(j.pl.vm + 424, 8)]) 0
      heap (Loop.tapped j.pl.vm o heap) :=
    GoSpent.store (own.callee h.frames.frame (k := 256) (d := w.a.depth - 256) (top := 40)
      (by have := h.frames.area.1; omega) (by omega)) (.tail _ (.head _)) storeLE_changes
  have clear : ∀ x, ¬w.a.Off x → Outside [(j.pl.vm + 424, 8)] x := fun x near r mem => by
    obtain rfl := List.mem_singleton.mp mem
    by_contra! inside
    obtain ⟨i, lt, rfl⟩ := Hits.offset (r := (j.pl.vm + 424, 8)) inside
    exact near (own.off.2 i lt)
  obtain ⟨keeps, hold⟩ := kept_frames h.frames.frame h.frames.area.1 h.frames.area.2
    low clear h.keeps h.hold
  have field (off k : Nat) (fits : off + k ≤ 440) (away : off + k ≤ 424 ∨ 432 ≤ off) :=
    R.tap_field (j := j.under 256) (o := o) (heap := heap) fits away
  exact {
    ready := R.tapped (j := j.under 256) old table done
    frames := h.frames.after step fun x mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact own.apart x mem
    keeps := keeps
    hold := hold
    spent := by
      have back := tapped_back (o := o) own m
      have grown := (back.trans h.spent.grown).trans step.grown
      rw [Nat.zero_add, Nat.add_zero] at grown
      refine ⟨grown, fun x safe off => ?_⟩
      by_cases two : Hits (j.pl.vm + 424, 8) x
      · exact tapped_same tapped_read two
      · exact (tapped_away two).trans ((h.spent.kept x (safe.grown back) off).trans
          (tapped_away two).symm)
    same := fun x mem => (R.tap_inputs (j := j.under 256) mem).trans
      ((h.same x mem).trans (R.tap_inputs (j := j.under 256) mem).symm)
    fields := fun x hit => by
      by_cases two : Hits (j.pl.vm + 424, 8) x
      · exact tapped_same tapped_read two
      · exact (tapped_away two).trans ((h.fields x hit).trans (tapped_away two).symm)
    index := (field 152 8 (by decide) (by decide)).trans h.index
    zeros := ⟨(field 328 8 (by decide) (by decide)).trans h.zeros.1,
      (field 376 8 (by decide) (by decide)).trans h.zeros.2⟩ }

end BtcLean.Impl.ISA.RV64.Loop
