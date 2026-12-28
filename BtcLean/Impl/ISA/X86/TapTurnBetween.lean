import BtcLean.Impl.ISA.RV64.LoopTapped
import BtcLean.Impl.ISA.X86.TapStartHanded
import BtcLean.Impl.ISA.X86.WitnessTurnBetween

/-!
  # Step after the pointer to the Taproot data changed on x86-64

  For a Taproot script path verifyWitnessProgram stores a pointer to new data in the engine.
  Nothing else in the loop changes this word. So the rest of Step looks as if the word had
  been there at the end of the script before.

  Checked claims:
  * The facts on the frames of Step and on the changes hold for the engine with the pointer.
  * A return of the loop with this engine is a return of the loop from the state before.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessStart (tapWrites)

variable {j : Job} {w : Turn} {m heap out : Memory} {back obj : Word} {o : Nat → Word}
  {cost more : Nat}

/-- What the function changes, seen from the end of the script. -/
theorem Between.taken (h : Between j w back o [] cost m heap)
    (b : Stage j.p j.H turnLayout (tapWrites j.pl.vm j.pl.main) (w.a.sp - word 248) w.g
      (w.a.depth - 248) w.I m heap (stepSaved j.pl.vm back o) more out) :
    GoSpent j.H w.a.sp (turnWords j.pl ++ [(j.pl.vm + 424, 8)]) (cost + more) m out := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have second := narrow h.steady.2 (by omega) b.effect h.kept.holds b.kept.holds
  refine (h.spent.wider (fun r mem => List.mem_append_left _ mem) le_rfl).trans
    (second.wider (fun r mem => ?_) le_rfl)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  rcases mem with rfl | (rfl | rfl | rfl | rfl | rfl) | rfl
  · exact .inr rfl
  all_goals exact .inl (by simp [turnWords, h.rows])

/-- The facts after the call, for the engine with the pointer `obj`. -/
theorem Between.tapped (h : Between j w back o [] cost m heap)
    (old : j.ctx.sigVersion ≠ .tapscript) (table : j.pl.table.toNat % 8 = 0)
    (done : w.pos = j.ctx.script.length)
    (b : Stage j.p j.H turnLayout (tapWrites j.pl.vm j.pl.main) (w.a.sp - word 248) w.g
      (w.a.depth - 248) w.I m heap (stepSaved j.pl.vm back o) more out)
    (read : readLE out (j.pl.vm + 424) 8 = obj) :
    Between (j.tapped obj) w back o [] (cost + more) (Loop.tapped j.pl.vm obj m) out := by
  have same : ∀ x, w.I x → Loop.tapped j.pl.vm obj m x = m x := fun x mem =>
    h.ready.tap_inputs (j := j.under 256) mem
  have f := b.kept.frame
  exact {
    ready := h.ready.tapped (j := j.under 256) old table done
    free := .none
    kept := { b.kept with
      frame := { f with
        bound := by rw [Taproot.read_kept same f.guard.2.2]; exact f.bound
        mark := by rw [Taproot.read_kept same f.guard.2.2]; exact f.mark
        same := fun x mem => (f.same x mem).trans (same x mem).symm } }
    spent := (h.taken b).tapped (tapped_back (h.ready.tap_own (j := j.under 256)) m) read
    rows := h.rows }

/-- The code between two scripts does not depend on the pointer. -/
theorem _root_.BtcLean.Impl.ISA.X86.Loop.TurnCode.tapped {lib : Library} {d : Nat}
    (N : TurnCode j lib d) : TurnCode (j.tapped obj) lib d :=
  ⟨N.code, N.loop, N.clear, N.error, N.deep⟩

/-- The words of the frames above Step do not hold the pointer. -/
theorem slot_tapped (h : Ready (j.under 256) w m) {off : Nat} (fits : off + 8 ≤ w.a.top) :
    readLE (Loop.tapped j.pl.vm obj m) (w.a.sp + word off) 8 = readLE m (w.a.sp + word off) 8 :=
  storeLE_changes.read fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ((h.tap_own (j := j.under 256)).frame h.frame fits).flip

/-- The loop still has its own frame. -/
theorem _root_.BtcLean.Impl.ISA.X86.Loop.Holding.tapped {link : Word} (h : Ready (j.under 256) w m)
    (top : 64 ≤ w.a.top) (hold : Holding link j.pl.vm w.a.sp m) :
    Holding link (j.tapped obj).pl.vm w.a.sp (Loop.tapped j.pl.vm obj m) :=
  ⟨(slot_tapped h (by omega)).trans hold.1, (slot_tapped h (by omega)).trans hold.2⟩

/-- Step saves the same words of the frames above it. -/
theorem saved_tapped (h : Ready (j.under 256) w m) (top : 64 ≤ w.a.top) :
    stepSaved j.pl.vm back (outer (Loop.tapped j.pl.vm obj m) (w.a.sp - word 248)) =
      stepSaved j.pl.vm back (outer m (w.a.sp - word 248)) := by
  have same (i : Nat) (lt : i < 6) :
      outer (Loop.tapped j.pl.vm obj m) (w.a.sp - word 248) i =
        outer m (w.a.sp - word 248) i := by
    have up : w.a.sp - word 248 + word (264 + 8 * i) = w.a.sp + word (16 + 8 * i) := by
      rw [show 264 + 8 * i = 248 + (16 + 8 * i) by omega, word, word, word, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [outer, outer, up]
    exact slot_tapped h (by omega)
  simp only [stepSaved, same _ (by decide : 0 < 6), same _ (by decide : 1 < 6),
    same _ (by decide : 2 < 6), same _ (by decide : 3 < 6), same _ (by decide : 4 < 6),
    same _ (by decide : 5 < 6)]

/-- The return of the loop, seen from the memory before the call. No opcode of the last script
changes anything in the new object `obj` that was in use before. -/
theorem _root_.BtcLean.Impl.ISA.X86.Loop.Over.untapped {ver : Script.SigVersion}
    {ex : List (Word × Nat)} {link : Word} {good : Prop} {t : State} (h : Ready (j.under 256) w m)
    (old : j.ctx.sigVersion ≠ .tapscript)
    (free : ∀ q ∈ tapWords obj ver, ∀ x, Hits q x → ¬j.H.live m x)
    (L : Over (j.tapped obj) w link (ex ++ tapWords obj ver) good (Loop.tapped j.pl.vm obj m) t) :
    Over j w link ex good m t := by
  obtain ⟨price, spent⟩ := L.spent
  have first : j.H.Grown 0 m (Loop.tapped j.pl.vm obj m) := h.tap_grown (j := j.under 256)
  have words : wholeWords (j.tapped obj) w = wholeWords j w := by
    revert old
    simp only [wholeWords, stretchWords, cells, Job.tapped]
    cases j.ctx.sigVersion <;> simp [tapWords]
  rw [words] at spent
  refine ⟨L.run, L.verdict, 0 + price, first.trans spent.grown, fun x safe off => ?_⟩
  have away : ¬Hits (j.pl.vm + 424, 8) x := Nat.not_lt.mpr (off (j.pl.vm + 424, 8)
    (List.mem_append_right _ (List.mem_cons_of_mem _ (by simp [stretchWords, stillWords]))))
  rw [← tapped_away (o := obj) (m := m) away]
  refine spent.kept x (safe.grown first) fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact off q (List.mem_append_left _ mem)
    · exact Nat.le_of_not_lt fun hit => free q mem x hit safe.live
  · exact off q (List.mem_append_right _ mem)

end BtcLean.Impl.ISA.X86.WitnessTurn
