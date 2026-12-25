import BtcLean.Impl.ISA.X86.FinalCheckMarked
import BtcLean.Impl.ISA.X86.KeyPathTapped
import BtcLean.Impl.ISA.X86.LoopOver
import BtcLean.Impl.ISA.X86.WitnessTurnEngine

/-!
  # The end of the loop after a valid key spend on x86-64

  After a nil error of verifyWitnessProgram Step goes on as after every script.
  No script is left, so the loop asks CheckErrorCondition for the verdict. This
  function sees the mark in the Taproot data and returns nil.

  Checked claims:
  * With the mark the loop returns nil, whatever is on the main stack.
  * It changes only the words that a run of the loop may change.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (DisjointRead Memory Word readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop

set_option maxRecDepth 65536

/-- Step is at the place where all cases of the end of a script meet, after a valid key
spend. The Taproot data lies at `obj`. -/
structure Marked (j : Job) (w : Turn) (obj : Word) (cost : Nat) (m : Memory) (t : State) :
    Prop where
  /-- The place in Step. -/
  run : Runs (btcdAMD64EngineStepBase + word 1220) (w.a.sp - word 248) w.g t
  /-- The engine. -/
  self : t.regs 2 = j.pl.vm
  /-- The frames and the changes. -/
  tapped : Tapped j w (outer m (w.a.sp - word 248)) cost m t.mem
  /-- The fields of the engine for the rest of Step. The index is behind the last script. -/
  board : Board j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I t.mem j.pl.vm
    [(152, 8, word 2), (160, 8, 0), (376, 8, 0), (136, 8, word 2), (128, 8, j.pl.table),
      (80, 2, 0), (328, 8, 0)]
  /-- The Taproot data is an object of its own. -/
  object : GoOwned j.p j.H w.a w.I obj 72 t.mem ∧ obj ≠ 0 ∧ DisjointRead obj 72 j.pl.vm 440
  /-- The engine holds it. -/
  held : readLE t.mem (j.pl.vm + 424) 8 = obj
  /-- It has the mark that the spend succeeds. -/
  mark : readLE t.mem (obj + 64) 1 = 1

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {link obj : Word} {cost d : Nat}
  {s : State}

private theorem up (sp : Word) (k : Nat) : sp + 8 + word k = sp + word (8 + k) := by
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

private theorem hole (sp : Word) : sp + 8 - 8 = sp := BitVec.add_sub_cancel _ _

/-- The words that the end of Step changes are apart from every object outside the engine. -/
private theorem switch_clear {vm b : Word} {n : Nat} (apart : DisjointRead vm 440 b n) :
    Clear (switchWords vm) b n := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact apart.storeField 152 16 (by decide)
  · exact apart.storeField 168 8 (by decide)
  · exact apart.storeField 176 88 (by decide)
  · exact apart.storeField 376 8 (by decide)

/-- The loop returns nil. -/
theorem Marked.leaves (h : Marked j w obj cost m s) (N : TurnCode j lib d)
    (check : ∀ I m, j.extra I m →
      Linked j.p I m (btcdAMD64CheckErrorConditionBase, btcdAMD64CheckErrorCondition))
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (hold : Holding link j.pl.vm w.a.sp m) :
    CheckedArrives j.p s (Over j w link [] True m) := by
  have ready := h.tapped.ready
  have big : j.need + 256 ≤ w.a.depth := ready.area.1
  have enough := N.deep
  have e : Engine j.p w.I j.ctx j.pl m := ready.holds.engine
  have user := (N.clear _ _ ready.extra).needs.slices.user
  obtain ⟨own, some', apart⟩ := h.object
  have zero : w.a.sp + word 0 = w.a.sp := BitVec.add_zero _
  -- Step returns to the loop.
  refine arrives_bind (tail (S := fun _ => ([], 0, 0)) (n := 2) (k := 2)
    (N.code _ _ ready.extra).step (N.code _ _ ready.extra).tables user
    (h.tapped.steady.2.rebase) (by omega) h.tapped.kept h.board h.run h.self (by decide)
    (by decide) fun i le lt => absurd lt (by omega)) fun t T => ?_
  rw [show nextIndex (fun _ => ([], 0, 0)) 2 2 = 2 from
    ite_eq_right fun yes => absurd yes.1 (Nat.lt_irrefl _)] at T
  have spent := h.tapped.spent.trans (turn_spent (w := w) (advance_turn (switch_advance T.spent)))
  obtain ⟨same, frame⟩ := ready.stretch (j := j.under 256) spent
  have extra := j.steady _ _ _ t.mem ready.extra fun x mem => ⟨mem, same x mem⟩
  have loop := N.loop _ _ extra
  have hold1 := T.holding hold
  have tap := (tap_own ready).after spent.grown
  have mine := own.after T.spent.grown
  have held1 : readLE t.mem (j.pl.vm + 424#64) 8 = obj :=
    (T.spent.read ((tap_own ready).after h.tapped.spent.grown).safe fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact PayToHash.fields_apart (a := j.pl.vm) (i := 152) (k := 16) (j := 424) (n := 8)
          (by decide) (by decide) (by decide)
      · exact PayToHash.fields_apart (a := j.pl.vm) (i := 168) (k := 8) (j := 424) (n := 8)
          (by decide) (by decide) (by decide)
      · exact PayToHash.fields_apart (a := j.pl.vm) (i := 176) (k := 88) (j := 424) (n := 8)
          (by decide) (by decide) (by decide)
      · exact PayToHash.fields_apart (a := j.pl.vm) (i := 376) (k := 8) (j := 424) (n := 8)
          (by decide) (by decide) (by decide)).trans h.held
  have mark1 : readLE t.mem (obj + 64) 1 = 1 :=
    (T.spent.read (own.safe.field 64 1 (by decide))
      (switch_clear (apart.flip.field 64 1 (by decide)))).trans h.mark
  -- The loop calls the check.
  have slot : UserSpan j.p.writable (w.a.sp + 8 - 8) 8 := by
    rw [hole]
    have := user.write (frame.held.high (off := 0) (n := 8) frame.held.write (by omega))
    rwa [zero] at this
  refine arrives_bind (Rounds.checks (vm := j.pl.vm) loop.2.2 loop.1 T.run T.reply.1 T.reply.2
    (user.read (frame.held.high (off := 8) (n := 40) frame.held.read (by omega)))
    (by rw [up]; exact hold1.2) slot) fun u ⟨⟨run1, mem1⟩, self1, _⟩ => ?_
  rw [hole] at run1 mem1
  have writes : Changes [(w.a.sp, 8)] t.mem u.mem := by
    rw [mem1]
    exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _
  have back : readLE u.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 56 := by
    rw [mem1]
    exact Scan.read_eight _ _ _
  have away : ∀ x, w.a.Off x → u.mem x = t.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact frame.held.off_base off (by omega)
  have frame1 := area_frame frame away
  have grown1 := area_grown frame.held away
  have extra1 := j.steady _ _ _ u.mem extra fun x mem => ⟨mem, away x (frame.off x mem)⟩
  have sp := run1.stack
  have g := run1.thread
  have code := check _ _ extra1
  have enter : GoEnter j.p j.H w.a.depth 24 FinalCheck.here btcdAMD64CheckErrorCondition w.I
      u.mem u :=
    ⟨by rw [sp, g]; exact run1, code.2.2, by rw [sp, back]; decide,
      by rw [sp, g]; exact frame1.enter le_rfl (by omega)⟩
  have quiet {b : Word} {n : Nat} (own : GoOwned j.p j.H w.a w.I b n t.mem) (heap : Memory)
      (one : GoSpent j.H w.a.sp [(w.a.sp + word 8, 16)] 0 u.mem heap) :
      readLE heap b n = readLE t.mem b n := by
    refine (one.read (own.safe.mono fun _ s => s.grown grown1) fun r mem => ?_).trans
      (writes.read fun r mem => ?_)
    · obtain rfl := List.mem_singleton.mp mem
      exact own.frame frame (by omega)
    · obtain rfl := List.mem_singleton.mp mem
      have := own.frame frame (off := 0) (l := 8) (by omega)
      rwa [zero] at this
  refine arrives_bind (FinalCheck.marked_run (o := obj) enter code user (by omega) self1 e.read
    ⟨own.read.field 64 1 (by decide), some'⟩ (by
      rw [sp]
      intro heap one
      exact ⟨(quiet tap heap one).trans held1,
        (quiet (PayToHash.part_owned mine 64 1 (by decide)) heap one).trans mark1⟩))
    fun q ⟨run2, nil, effect⟩ => ?_
  have run2 : Runs _ _ _ q := run2
  rw [sp, g, back] at run2
  rw [sp] at effect
  have spent2 := effect.spent
  have frame2 : GoFrame j.p j.H w.a w.g w.I u.mem q.mem :=
    spent2.frame frame1 fun x mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact frame.held.off_high (off := 8) (frame.off x mem) (by omega)
  have loop2 := N.loop _ _ (j.steady _ _ _ q.mem extra1 fun x mem => ⟨mem, frame2.same x mem⟩)
  have link2 : readLE q.mem (w.a.sp + 8 + word 24) 8 = link := by
    rw [up]
    refine (spent2.read (frame1.slot (off := 32) (k := 8) (by omega)) fun r one => ?_).trans
      ((writes.read fun r one => ?_).trans hold1.1)
    · obtain rfl := List.mem_singleton.mp one
      exact frame.clear (l := 8) (n := 16) (by omega) (by omega) (by omega)
    · obtain rfl := List.mem_singleton.mp one
      have := frame.clear (l := 0) (n := 8) (off := 32) (k := 8) (by omega) (by omega) (by omega)
      rwa [zero] at this
  have area : UserSpan j.p.readable (w.a.sp + 8) 40 :=
    user.read (frame2.held.high (off := 8) (n := 40) frame2.held.read (by omega))
  have first : GoSpent j.H w.a.sp (wholeWords j w) _ m t.mem :=
    spent.wider (fun q mem => .tail _ mem) le_rfl
  have second : GoSpent j.H w.a.sp (wholeWords j w) 0 t.mem u.mem :=
    ⟨grown1, fun x safe out => writes x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact Inside.outside (r := (w.a.sp, 8)) (q := (w.a.sp, 24))
        ⟨0, zero.symm, show 0 + 8 ≤ 24 by decide⟩ (out _ (.head _))⟩
  have third : GoSpent j.H w.a.sp (wholeWords j w) 0 u.mem q.mem :=
    ⟨spent2.grown, fun x safe out => spent2.kept x safe fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact Inside.outside (r := (w.a.sp + 8, 16)) (q := (w.a.sp, 24))
        ⟨8, rfl, show 8 + 16 ≤ 24 by decide⟩ (out _ (.head _))⟩
  refine arrives_mono (Rounds.leaves loop2.2.2 loop2.1 run2 area (by rwa [link2]))
    fun v ⟨run3, value, mem⟩ => ⟨?_, iff_of_true (value.trans nil) trivial, _,
      by rw [mem]; exact (first.trans second).trans third⟩
  rwa [link2, up] at run3

end BtcLean.Impl.ISA.X86.WitnessKeyPath
