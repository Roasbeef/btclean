import BtcLean.Impl.ISA.X86.LoopTurnNeeds
import BtcLean.Impl.ISA.X86.LoopTurns

/-!
  # From one script to the next in btcd's loop on x86-64

  At the end of a script Step returns an error for an open conditional. Else it
  clears the altstack and goes on. This module has the default case, in which
  Step takes the next script of the list.

  Checked claims:
  * With an open conditional the loop returns an error.
  * Else the loop calls Step for the first opcode of the next script, on the
    stack that the last script left. If no script is left, then Step says that
    the engine is done.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)

set_option maxRecDepth 65536

/-- The loop for the script with the number `i`. -/
abbrev _root_.BtcLean.Impl.ISA.Loop.Job.script (j : Job) (S : Scripts) (i : Nat) : Job :=
  j.goto i (S i).2.1 (S i).2.2 (S i).1

/-- Step returned to the loop and says that the engine is done. The last script
ended at the place `w` with the memory `m`. -/
structure Ended (j : Job) (w : Turn) (link : Word) (m : Memory) (t : State) : Prop where
  /-- The loop is behind its call of Step. -/
  run : Runs (btcdAMD64ExecuteLoopBase + word 31) (w.a.sp + 8) w.g t
  /-- The engine is done, and there is no error. -/
  reply : t.regs 0 = 1 ∧ t.regs 3 = 0
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp t.mem
  /-- The state at the end of the script. -/
  ready : Ready (j.under 256) w m
  /-- The changes after it. -/
  spent : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) m t.mem
  /-- The index is behind the last script. -/
  index : ∃ i, readLE t.mem (j.pl.vm + 152) 8 = word i ∧ j.pl.count ≤ i ∧ i < 2 ^ 62

variable {j : Job} {lib : Library} {w : Turn} {d : Nat} {link : Word} {S : Scripts} {s : State}

private theorem up (sp : Word) (k : Nat) : sp + 8 + word k = sp + word (8 + k) := by
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

/-- The loop calls Step after it returned nil. The main stack can have any size. -/
theorem recalls (loop : Linked j.p w.I s.mem (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop))
    (user : Canonical j.p) (h : Primed (j.under 256) w s.mem) (top : 48 ≤ w.a.top)
    (hold : Holding link j.pl.vm w.a.sp s.mem)
    (stays : readLE s.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 31)
    (run : Runs (btcdAMD64ExecuteLoopBase + word 31) (w.a.sp + 8) w.g s)
    (more : s.regs 0 = 0) (good : s.regs 3 = 0) :
    CheckedArrives j.p s fun t => AtCall j w t ∧ t.mem = s.mem := by
  have high : UserSpan j.p.readable (w.a.sp + 8) 40 :=
    user.read (h.frame.held.high (off := 8) (n := 40) h.frame.held.read (by omega))
  have hole : w.a.sp + 8 - 8 = w.a.sp := BitVec.add_sub_cancel _ _
  have slot : UserSpan j.p.writable (w.a.sp + 8 - 8) 8 := by
    rw [hole]
    have := user.write (h.frame.held.high (off := 0) (n := 8) h.frame.held.write (by omega))
    rwa [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at this
  refine arrives_mono (Rounds.again (vm := j.pl.vm) loop.2.2 loop.1 run more good high
    (by rw [up]; exact hold.2) slot) fun t ⟨enters, self⟩ => ?_
  have same : t.mem = s.mem := by
    rw [enters.2, hole]
    exact store_same stays
  have run := enters.1
  rw [hole] at run
  exact ⟨⟨run, by rw [same, stays]; decide, user, self, by rw [same]; exact h⟩, same⟩

/-- The same for a stack within the limit. -/
theorem enters (loop : Linked j.p w.I s.mem (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop))
    (user : Canonical j.p) (h : Ready (j.under 256) w s.mem) (top : 48 ≤ w.a.top)
    (hold : Holding link j.pl.vm w.a.sp s.mem)
    (stays : readLE s.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 31)
    (run : Runs (btcdAMD64ExecuteLoopBase + word 31) (w.a.sp + 8) w.g s)
    (more : s.regs 0 = 0) (good : s.regs 3 = 0) :
    CheckedArrives j.p s fun t => Round j w link t ∧ t.mem = s.mem :=
  arrives_mono (recalls loop user h.toPrimed top hold stays run more good) fun t ⟨c, same⟩ =>
    ⟨⟨⟨c.run, c.canonical, c.user, c.self, by rw [same]; exact h⟩, by rw [same]; exact stays,
      by rw [same]; exact hold⟩, same⟩

/-- A script with an open conditional makes the loop fail. -/
theorem open_breaks (N : TurnCode j lib d) (h : Ready (j.under 256) w s.mem)
    (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47) (opened : w.st.conditions ≠ [])
    (room : j.H.charge 24 ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (Broke j w link s) s := by
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  have code := N.code _ _ h.extra
  have error := N.error _ _ h.extra
  have user := (N.clear _ _ h.extra).needs.slices.user
  have e : Engine j.p w.I j.ctx j.pl s.mem := h.holds.engine
  have some : readLE s.mem (j.pl.vm + 360) 8 ≠ 0 := by
    have eq : readLE s.mem (j.pl.vm + 360) 8 = word w.st.conditions.length := h.holds.record.2.1
    have pos := List.length_pos_iff.mpr opened
    have small := h.holds.conditions.2.1
    have big := h.holds.conditions.2.2.1
    rw [eq]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change _ = 0 at this
    omega
  have rich : j.H.charge 24 ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  have back : readLE s.mem w.a.sp 8 = btcdAMD64ExecuteLoopBase + word 31 := by
    have := keeps.1
    rwa [show w.a.sp - word 248 + word 248 = w.a.sp from BitVec.sub_add_cancel _ _] at this
  refine Served.block (Stepping.unclosed (turning h top keeps) code.step user run self e.read some)
    fun t ⟨run1, same⟩ => ?_
  have deep' := N.deep
  rw [← same] at h code error back hold
  refine (Stepping.fails code.step error user h.frame (by omega) (by omega) Stepping.open_fills
    Stepping.open_ends (by decide) run1 (by rw [back]; decide) (by rw [same]; exact rich)).bind
    fun u ⟨⟨run2, bad⟩, spent⟩ => ?_
  rw [back] at run2
  have wide : GoSpent j.H w.a.sp (stretchWords j w) (j.H.charge 24) t.mem u.mem :=
    spent.wider (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      simp [stretchWords]) le_rfl
  obtain ⟨kept, frame⟩ := h.stretch wide
  have loop := N.loop _ _ (j.steady _ _ _ u.mem h.extra fun x mem => ⟨mem, kept x mem⟩)
  have hold2 := hold.stretch h.toPrimed (by omega) wide
  have area : UserSpan j.p.readable (w.a.sp + 8) 40 :=
    user.read (frame.held.high (off := 8) (n := 40) frame.held.read (by omega))
  have link2 : readLE u.mem (w.a.sp + 8 + word 24) 8 = link := by
    rw [up]
    exact hold2.1
  refine Served.block (Rounds.stops loop.2.2 loop.1 run2 bad area (by rwa [link2]))
    fun v ⟨run3, res, mem3⟩ => .done ⟨?_, by rw [res]; exact bad, j.H.charge 24, ?_⟩
  · rwa [link2, up] at run3
  · rw [mem3, ← same]
    exact wide

/-- The default case. The number `spare i` is the heap that has to be left at the
end of the script `i`. -/
theorem forward (N : TurnNeeds j lib d S) (h : Ready (j.under 256) w s.mem) (top : 64 ≤ w.a.top)
    (closed : w.st.conditions = [])
    (kind : Default j.pl.index (readLE s.mem (j.pl.vm + 82) 1) (readLE s.mem (j.pl.vm + 392) 8))
    (bare : readLE s.mem (j.pl.vm + 392) 8 = 0 ∨
      ∀ i < j.pl.count, j.pl.index < i → ∀ t ∈ Token.readAll (S i).1, Bare t.opcode)
    {spare : Nat → Nat} (room : j.H.charge 24 ≤ w.spare)
    (rich : ∀ i < j.pl.count, j.pl.index < i →
      (S i).1.length * j.fee + spare i + j.H.charge 24 ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (fun t =>
      (nextIndex S (j.pl.index + 1) j.pl.count < j.pl.count ∧
        Round (j.script S (nextIndex S (j.pl.index + 1) j.pl.count))
          (w.start (fun _ => False) w.st.stack 0 (spare (nextIndex S (j.pl.index + 1) j.pl.count)))
          link t ∧
        GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) s.mem t.mem) ∨
      j.pl.count ≤ nextIndex S (j.pl.index + 1) j.pl.count ∧ Ended j w link s.mem t) s := by
  have rich' : j.H.charge 24 ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  have below : j.pl.index < j.pl.count := h.holds.engine.index.2
  have list := N.entry _ _ h.extra
  have few := N.few
  have clear := N.clear _ _ h.extra
  have user := clear.needs.slices.user
  refine (advances clear (N.code _ _ h.extra).tables h N.deep top closed rich' few kind
    (N.version _ _ h.extra) (fun i _ lt => list i lt) (by decide) run self keeps hold).bind
    fun t T => ?_
  have more : j.pl.index < nextIndex S (j.pl.index + 1) j.pl.count ∧
      nextIndex S (j.pl.index + 1) j.pl.count < 2 ^ 62 := by
    unfold nextIndex
    split <;> omega
  generalize nextIndex S (j.pl.index + 1) j.pl.count = i at T more
  by_cases lt : i < j.pl.count
  swap
  · exact .done (.inr ⟨Nat.not_lt.mp lt, T.run, ⟨T.reply.1.trans (ite_eq_right lt), T.reply.2⟩,
      T.hold, h, T.spent, i, T.index, Nat.not_lt.mp lt, more.2⟩)
  have ready : Ready ((j.script S i).under 256)
      (w.start (fun _ => False) w.st.stack 0 (spare i)) t.mem := by
    refine Ready.advance (j := j.under 256) h T.spent closed N.base.1 (list i lt)
      ⟨T.index, lt⟩ T.zeros (T.token lt) (N.parsed i lt)
      ⟨N.base.2, bare.imp_right fun all => all i lt more.1⟩ ?_
    have one := rich i lt more.1
    have two : _ + w.spare ≤ j.H.room s.mem := h.enough
    have three : j.H.room s.mem ≤ j.H.room t.mem + j.H.charge 24 := T.spent.grown.room
    change (S i).1.length * j.fee + spare i ≤ j.H.room t.mem
    omega
  refine Served.block (enters (j := j.script S i) (N.loop _ _ ready.extra) user ready (by
    change 48 ≤ w.a.top; omega) T.hold T.stays T.run (T.reply.1.trans (ite_eq_left lt)) T.reply.2)
    fun u ⟨round, mem⟩ => .done (.inl ⟨lt, round, ?_⟩)
  rw [mem]
  exact T.spent

end BtcLean.Impl.ISA.X86.Loop
