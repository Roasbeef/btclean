import BtcLean.Impl.ISA.RV64.LoopOver
import BtcLean.Impl.ISA.RV64.LoopPressedStep
import BtcLean.Impl.ISA.RV64.LoopRounds

/-!
  # The first round of the loop with more than 1,000 items on RV64

  Checked claims:
  * If a script starts with more than 1,000 items and its first opcode can add an
    item, then the loop returns an error, and the Script rule fails too.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {J : Word → Prop} {link : Word} {s : State}
  {t : Token} {rest : List UInt8} {bulk cost : Nat} {m heap : Memory}

/-- A step that finds too many items changes the header of the main stack and words of a
stretch. -/
theorem push_stretch {sp : Word}
    (spent : GoSpent j.H sp (loopWords w.a.sp j.pl.vm ++ pushWords j w.conds w.room) cost m heap) :
    GoSpent j.H sp ((j.pl.vm + 288, 24) :: stretchWords j w) cost m heap :=
  spent.mono fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, one, inner⟩ := loop_inside (j := j) mem
      exact ⟨q, .tail _ one, inner⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, .refl _⟩
    · exact ⟨r, .tail _ (List.mem_append_right _ mem), .refl r⟩

/-- These changes keep the fewer inputs, the frame and the words of the callers. -/
theorem Packed.stretch (c : Packed j w.a w.g w.I w.st J m) (h : Primed (j.under 256) w m)
    (spent : GoSpent j.H w.a.sp ((j.pl.vm + 288, 24) :: stretchWords j w) cost m heap) :
    (∀ x, J x → heap x = m x) ∧ GoFrame j.p j.H w.a w.g J heap heap ∧
      ∀ off n, off + n ≤ 8 ∨ 16 ≤ off → off + n ≤ w.a.top →
        readLE heap (w.a.sp + word off) n = readLE m (w.a.sp + word off) n := by
  have top : 16 ≤ w.a.top := h.area.2
  have f := h.frame.fewer c.less c.guard
  have spare : ∀ x, J x → Outside ((j.pl.vm + 288, 24) :: stretchWords j w) x := by
    intro x mem r one
    rcases List.mem_cons.mp one with rfl | one
    · exact c.header.apart x mem
    rcases List.mem_append.mp one with one | one
    · rcases List.mem_cons.mp one with rfl | one
      · exact f.held.off_high (f.off x mem) (by omega)
      · exact (h.holds.still r one).apart x (c.less x mem)
    · exact (h.holds.owned r one).apart x (c.less x mem)
  refine ⟨fun x mem => spent.kept x (f.safe x mem) (spare x mem), (spent.frame f spare).rebase,
    fun off n place high => spent.read (f.slot high) fun r mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (c.header.frame f high).flip
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact f.clear (by omega) high (by omega)
    · exact ((h.holds.still r mem).frame f high).flip
  · exact ((h.holds.owned r mem).frame f high).flip

/-- If there are too many items and the first opcode can add one, then the loop returns an
error. -/
theorem pressed_round (N : StepNeeds j lib)
    (error : ∀ I m, j.extra I m → Method.ErrorNeeds j.p lib j.H I m) (runs : Pressing j lib bulk)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop))
    (top : 40 ≤ w.a.top) (h : AtCall j w link s) (c : Packed j w.a w.g w.I w.st J s.mem)
    (some' : adds t.opcode ≠ 0) (plain : j.ctx.sigVersion ≠ .tapscript)
    (room : bulk + j.H.charge 24 ≤ j.H.room s.mem)
    (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest)) :
    Served j.p lib (fun u => (∃ e, run j.ctx (j.ctx.script.drop w.pos) w.st = .error e) ∧
      Over j w link ((j.pl.vm + 288, 24) :: stretchWords j w) False s.mem u) s := by
  obtain ⟨pc, r, m⟩ := s
  obtain ⟨rfl, back, stack, thread, self, ready, kept⟩ := h
  dsimp only at back stack thread self ready kept c room
  refine (step_pressed N.code error runs N.deep N.few ready c some'
    (by rwa [Job.hoard_other plain, Nat.add_zero]) lt read stack thread self).bind
      fun ⟨pc1, r1, m1⟩ ⟨⟨e, bad⟩, ⟨pc1, sp1, g1, err⟩, cost, spent⟩ => ?_
  dsimp only at pc1 sp1 g1 err spent
  rw [back, show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc1
  subst pc1
  replace spent := push_stretch spent
  obtain ⟨same, frame1, words⟩ := Packed.stretch c ready spent
  have code1 := own _ _ (j.steady _ _ _ m1 c.extra fun x mem => ⟨mem, same x mem⟩)
  have low := words 0 8 (.inl le_rfl) (by omega)
  rw [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at low
  refine Served.block (breaks (w := { w with I := J }) code1 frame1 top
    ⟨low.trans kept.1, (words 32 8 (.inr (by decide)) (by omega)).trans kept.2⟩ sp1 g1 err)
    fun u ⟨pc2, sp2, g2, res, mem2⟩ => .done ⟨⟨e, ?_⟩, pc2, sp2, g2, iff_of_false res id, cost, ?_⟩
  · have cursor := Spend.tokenCursor lt read
    rw [List.drop_eq_getElem_cons lt, Script.Interpreter.run_cons_of_read _ read, cursor.1,
      bad]
  · rw [mem2]
    exact spent

end BtcLean.Impl.ISA.RV64.Loop
