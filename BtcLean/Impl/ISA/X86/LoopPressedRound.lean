import BtcLean.Impl.ISA.X86.LoopOver
import BtcLean.Impl.ISA.X86.LoopPressedStep

/-!
  # The first round of the loop with more than 1,000 items on x86-64

  Checked claims:
  * If a script starts with more than 1,000 items and its first opcode can add an
    item, then the loop returns an error, and the Script rule fails too.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {J : Word → Prop} {link : Word} {s : State}
  {t : Token} {rest : List UInt8} {bulk d cost : Nat} {m heap : Memory}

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
      ∀ off, 16 ≤ off → off + 8 ≤ w.a.top →
        readLE heap (w.a.sp + word off) 8 = readLE m (w.a.sp + word off) 8 := by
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
    fun off low high => spent.read (f.slot high) fun r mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (c.header.frame f high).flip
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact f.clear (by omega) high (by omega)
    · exact ((h.holds.still r mem).frame f high).flip
  · exact ((h.holds.owned r mem).frame f high).flip

/-- If there are too many items and the first opcode can add one, then the loop returns an
error. -/
theorem pressed_round (N : StepNeeds j lib d) (runs : Pressing j lib bulk)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop))
    (top : 48 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47) (h : AtCall j w s)
    (back : readLE s.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 31)
    (kept : Holding link j.pl.vm w.a.sp s.mem) (c : Packed j w.a w.g w.I w.st J s.mem)
    (some' : adds t.opcode ≠ 0) (plain : j.ctx.sigVersion ≠ .tapscript)
    (room : bulk + j.H.charge 24 ≤ j.H.room s.mem)
    (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest)) :
    Served j.p lib (fun u => (∃ e, run j.ctx (j.ctx.script.drop w.pos) w.st = .error e) ∧
      Over j w link [(j.pl.vm + 288, 24)] False s.mem u) s := by
  have ready := h.primed
  have user := h.user
  refine (step_pressed N.code N.error runs N.deep N.few h c some'
    (by rwa [Job.hoard_other plain, Nat.add_zero]) lt read).bind
      fun s1 ⟨⟨e, bad⟩, ⟨run1, err⟩, cost, spent⟩ => ?_
  replace spent := push_stretch spent
  rw [back] at run1
  obtain ⟨same, frame1, words⟩ := Packed.stretch c ready spent
  have code1 := own _ _ (j.steady _ _ _ s1.mem c.extra fun x mem => ⟨mem, same x mem⟩)
  have area : UserSpan j.p.readable (w.a.sp + 8) 40 :=
    user.read (frame1.held.high (off := 8) (n := 40) frame1.held.read (by omega))
  have up (k : Nat) : w.a.sp + 8 + word k = w.a.sp + word (8 + k) := by
    rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have link1 : readLE s1.mem (w.a.sp + 8 + word 24) 8 = link := by
    rw [up]
    exact (words 32 (by decide) (by omega)).trans kept.1
  refine Served.block (Rounds.stops code1.2.2 code1.1 run1 err area (by rwa [link1]))
    fun s2 ⟨run2, res, mem2⟩ => .done ⟨⟨e, ?_⟩, ?_, iff_of_false (by rwa [res]) id, cost, ?_⟩
  · have cursor := Spend.tokenCursor lt read
    rw [List.drop_eq_getElem_cons lt, Script.Interpreter.run_cons_of_read _ read, cursor.1]
    rw [bad]
  · rwa [link1, up] at run2
  · rw [mem2]
    exact spent.wider (fun q mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ .head _)
      fun mem => .tail _ (.tail _ mem)) le_rfl

end BtcLean.Impl.ISA.X86.Loop
