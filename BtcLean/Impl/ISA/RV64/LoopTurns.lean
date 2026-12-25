import BtcLean.Impl.ISA.LoopSteady
import BtcLean.Impl.ISA.RV64.LoopForward

/-!
  # From one script to the next in btcd's loop on RV64

  At the end of a script Step returns an error for an open conditional. Else it
  clears the altstack and goes on. This module has the default case, in which
  Step takes the next script of the list.

  Checked claims:
  * With an open conditional the loop returns an error.
  * Else the loop calls Step for the first opcode of the next script, on the
    stack that the last script left. If no script is left, then Step says that
    the engine is done.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)

set_option maxRecDepth 100000

/-- What the end of a script needs besides the state of the loop. -/
structure TurnNeeds (j : Job) (lib : Library) (S : Scripts) : Prop where
  /-- The code of Step. -/
  code : ∀ I m, j.extra I m → StepCode j.p I m
  /-- The code of the loop. -/
  loop : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop)
  /-- The removal of the altstack. -/
  clear : ∀ I m, j.extra I m → ClearCode j.p lib j.H I m
  /-- The conversion of an error. -/
  box : ∀ v m, j.extra v.I m → BoxCode (ground j v m) lib
  /-- The stack for DropN. -/
  deep : 248 ≤ j.need
  /-- The number of scripts is small. -/
  few : j.pl.count < 2 ^ 61
  /-- The version of the engine is zero. -/
  version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0
  /-- The next scripts of the list. -/
  entry : ∀ I m, j.extra I m → ∀ i < j.pl.count, j.pl.index < i →
    ScriptAt j.p I m j.pl.table i (S i).2.1 (S i).2.2 (S i).1
  /-- btcd has parsed them. -/
  parsed : ∀ i < j.pl.count, j.pl.index < i → Spend.Parses (S i).1
  /-- They run under the legacy rules. -/
  base : j.ctx.sigVersion = .base ∧ j.pl.tap = 0

/-- The loop for the script with the number `i`. -/
abbrev Job.at_ (j : Job) (S : Scripts) (i : Nat) : Job := j.goto i (S i).2.1 (S i).2.2 (S i).1

/-- Step returned to the loop and says that the engine is done. The last script
ended at the place `w` with the memory `m`. -/
structure Ended (j : Job) (w : Turn) (link : Word) (m : Memory) (t : State) : Prop where
  /-- The loop is behind its call of Step. -/
  pc : t.pc = btcdRV64ExecuteLoopBase + word 40
  /-- The stack pointer. -/
  stack : t.regs 2 = w.a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The engine is done, and there is no error. -/
  reply : t.regs 10 = 1 ∧ t.regs 11 = 0
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp t.mem
  /-- The state at the end of the script. -/
  ready : Ready (j.under 256) w m
  /-- The changes after it. -/
  spent : GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) m t.mem
  /-- The index is behind the last script. -/
  index : ∃ i, readLE t.mem (j.pl.vm + 152) 8 = word i ∧ j.pl.count ≤ i ∧ i < 2 ^ 62

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {r : Nat → Word} {link : Word}
  {S : Scripts}

/-- A script with an open conditional makes the loop fail. -/
theorem open_breaks (N : TurnNeeds j lib S) (h : Ready (j.under 256) w m) (top : 40 ≤ w.a.top)
    (opened : w.st.conditions ≠ []) (room : j.H.charge 24 ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (Broke j w link ⟨btcdRV64EngineStepBase + word 272, r, m⟩)
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  have deep : j.need + 256 ≤ w.a.depth := h.area.1
  have code := N.code _ _ h.extra
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have some : readLE m (j.pl.vm + 360) 8 ≠ 0 := by
    have eq : readLE m (j.pl.vm + 360) 8 = word w.st.conditions.length := h.holds.record.2.1
    have pos := List.length_pos_iff.mpr opened
    have small := h.holds.conditions.2.1
    have big := h.holds.conditions.2.2.1
    rw [eq]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change _ = 0 at this
    omega
  have rich : j.H.charge 24 ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  refine Served.block (Stepping.unclosed code.step.2.2 code.step.1 self e.read e.lined.1 some)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1
  subst pc1 mem1
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  refine (Stepping.fails (v := v) code.step (N.box v m1 h.extra) h.holds h.frame
    (by change 256 ≤ w.a.depth; omega) (by change 16 ≤ w.a.top; omega) Stepping.open_fills
    Stepping.open_fails (by decide) (sp1.trans stack) (g1.trans thread) keeps.1 rich).bind
    fun ⟨pc2, r2, m2⟩ ⟨⟨pc2, sp2, g2, bad⟩, spent⟩ => ?_
  dsimp only at pc2 sp2 g2 bad spent
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc2
  subst pc2
  have wide : GoSpent j.H w.a.sp (stretchWords j w) (j.H.charge 24) m1 m2 := spent _
  obtain ⟨same, frame⟩ := h.stretch wide
  have loop := N.loop _ _ (j.steady _ _ _ m2 h.extra fun x mem => ⟨mem, same x mem⟩)
  refine Served.block (breaks loop frame top (hold.stretch h top wide) sp2 g2 bad)
    fun t ⟨pc3, sp3, g3, res, mem3⟩ => .done ⟨pc3, sp3, g3, res, j.H.charge 24, ?_⟩
  rw [mem3]
  exact wide

/-- The default case. The number `spare i` is the heap that has to be left at the
end of the script `i`. -/
theorem forward (N : TurnNeeds j lib S) (h : Ready (j.under 256) w m) (top : 40 ≤ w.a.top)
    (closed : w.st.conditions = [])
    (kind : Stepping.Default j.pl.index (readLE m (j.pl.vm + 82) 1) (readLE m (j.pl.vm + 392) 8))
    (bare : readLE m (j.pl.vm + 392) 8 = 0 ∨
      ∀ i < j.pl.count, j.pl.index < i → ∀ t ∈ Token.readAll (S i).1, Bare t.opcode)
    {spare : Nat → Nat} (room : j.H.charge 24 ≤ w.spare)
    (rich : ∀ i < j.pl.count, j.pl.index < i →
      (S i).1.length * j.fee + spare i + j.H.charge 24 ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (fun t =>
      (nextIndex S (j.pl.index + 1) j.pl.count < j.pl.count ∧
        Round (Job.at_ j S (nextIndex S (j.pl.index + 1) j.pl.count))
          (w.start (fun _ => False) w.st.stack 0 (spare (nextIndex S (j.pl.index + 1) j.pl.count)))
          link t ∧
        GoSpent j.H w.a.sp (advanceWords j.pl) (j.H.charge 24) m t.mem) ∨
      j.pl.count ≤ nextIndex S (j.pl.index + 1) j.pl.count ∧ Ended j w link m t)
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  have rich' : j.H.charge 24 ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  have below : j.pl.index < j.pl.count := h.holds.engine.index.2
  have code := N.code _ _ h.extra
  have list := N.entry _ _ h.extra
  have few := N.few
  refine (clears (N.clear _ _ h.extra) h N.deep top closed rich' stack thread self keeps hold).bind
    fun ⟨pc1, r1, m1⟩ ⟨pc1, sp1, g1, keeps1, hold1, spent1, none1⟩ => ?_
  dsimp only at pc1 sp1 g1 keeps1 hold1 spent1 none1
  subst pc1
  refine Served.block (advances_all h top code few kind (N.version _ _ h.extra)
    (fun i gt lt => list i lt gt) spent1 none1 sp1 g1 keeps1 hold1) fun ⟨_, r2, m2⟩ T => ?_
  have more : j.pl.index < nextIndex S (j.pl.index + 1) j.pl.count ∧
      nextIndex S (j.pl.index + 1) j.pl.count < 2 ^ 62 := by
    unfold nextIndex
    split <;> omega
  generalize nextIndex S (j.pl.index + 1) j.pl.count = i at T more
  have pc2 : _ = _ := T.pc
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc2
  dsimp only at pc2
  subst pc2
  by_cases lt : i < j.pl.count
  swap
  · exact .done (.inr ⟨Nat.not_lt.mp lt, rfl, T.stack, T.thread,
      ⟨T.reply.1.trans (ite_eq_right lt), T.reply.2⟩, T.hold, h, T.spent,
      i, T.index, Nat.not_lt.mp lt, more.2⟩)
  have ready : Ready ((Job.at_ j S i).under 256)
      (w.start (fun _ => False) w.st.stack 0 (spare i)) m2 := by
    refine Ready.advance (j := j.under 256) h T.spent closed N.base.1 (list i lt more.1)
      ⟨T.index, lt⟩ T.zeros (T.token lt) (N.parsed i lt more.1)
      ⟨N.base.2, bare.imp_right fun all => all i lt more.1⟩ ?_
    have one := rich i lt more.1
    have two : _ + w.spare ≤ j.H.room m := h.enough
    have three : j.H.room m ≤ j.H.room m2 + j.H.charge 24 := T.spent.grown.room
    change (S i).1.length * j.fee + spare i ≤ j.H.room m2
    omega
  refine Served.block (enters (j := Job.at_ j S i) (N.loop _ _ ready.extra) ready top T.hold
    T.stack T.thread (T.reply.1.trans (ite_eq_left lt)) T.reply.2)
    fun t ⟨round, mem⟩ => .done (.inl ⟨lt, round, ?_⟩)
  rw [mem]
  exact T.spent

end BtcLean.Impl.ISA.RV64.Loop
