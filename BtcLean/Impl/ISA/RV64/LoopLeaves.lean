import BtcLean.Impl.ISA.RV64.LoopResting

/-!
  # The end of btcd's loop on RV64

  After the last script the loop calls CheckErrorCondition and returns its
  result.

  Checked claims:
  * The loop returns nil if and only if the final stack meets the rule.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {t : State} {link : Word}
  {clean : Bool}

/-- The engine is done. The memory `m` is the one at the end of a script, at the
place `w`. After it only the words of a change of the script changed, and the
main stack has the given items now. -/
structure Halted (j : Job) (w : Turn) (link : Word) (items : List Item) (m : Memory) (t : State) :
    Prop where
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
  spent : ∃ cost, GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem
  /-- The index is behind the last script. -/
  index : ∃ i k, readLE t.mem (j.pl.vm + 152) 8 = word i ∧
    readLE t.mem (j.pl.vm + 136) 8 = word k ∧ k ≤ i ∧ i < 2 ^ 62
  /-- The main stack. -/
  held : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main j.pl.rows items
  /-- It is within the limit. -/
  few : items.length ≤ 1000

/-- The end of the last script of a list. -/
theorem Ended.halted (h : Ended j w link m t) :
    ∃ items, w.st.stack = items.map Item.bytes ∧ Halted j w link items m t := by
  have e : Engine j.p w.I j.ctx j.pl m := h.ready.holds.engine
  obtain ⟨⟨items, eq, st⟩, scripts⟩ := h.ready.advance_kept h.spent
  obtain ⟨i, at_, le, lim⟩ := h.index
  refine ⟨items, eq, h.pc, h.stack, h.thread, h.reply, h.hold, h.ready,
    ⟨_, advance_turn h.spent⟩, ⟨i, j.pl.count, at_, ?_, le, lim⟩, st, ?_⟩
  · have := read_part scripts (e.read.field 128 24 (by decide)).1 (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans e.scripts.2
  · have : w.st.stack.length + w.st.altStack.length ≤ 1000 := h.ready.small
    rw [eq, List.length_map] at this
    omega

/-- The words of the engine are in place for the final check. -/
theorem Halted.resting {items : List Item} (h : Halted j w link items m t) :
    Resting j w link items t := by
  obtain ⟨cost, turn⟩ := h.spent
  have ready := h.ready
  have e : Engine j.p w.I j.ctx j.pl m := ready.holds.engine
  have amount : Span w.I (j.pl.vm + 416) 8 :=
    e.fixed (j.pl.vm + 416, 8) (by simp [fixedWords])
  obtain ⟨same, frame⟩ := ready.stretch (turn_spent (w := w) turn)
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have old : Handler.Stage (ground j v m) v.a m := ready.holds.stage ready.frame
  exact ⟨h.pc, h.stack, h.thread, h.reply, h.hold,
    j.steady _ _ _ t.mem ready.extra fun x mem => ⟨mem, same x mem⟩,
    old.rebase frame same turn.grown,
    fun r one => (ready.holds.still r one).after turn.grown,
    ⟨e.read.1, amount⟩, h.index, h.held, h.few⟩

/-- The loop checks the final stack and returns. -/
theorem Halted.leaves {items : List Item} (h : Halted j w link items m t)
    (N : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop))
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (top : 48 ≤ w.a.top) (deep : 208 ≤ w.a.depth)
    (room : j.H.charge 24 + j.H.charge 24 ≤ j.H.room t.mem)
    (rules : ∀ heap, (∀ x, w.I x → heap x = t.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = t.mem x) →
      FinalCheck.Rules j.p j.pl.vm 1 heap clean) :
    Served j.p lib (Over j w link (turnWords j.pl) (TopTrue clean (items.map Item.bytes)) m) t := by
  obtain ⟨cost, turn⟩ := h.spent
  refine (h.resting.leaves N C top deep room rules).mono fun u over => over.after turn ?_
  intro q mem
  obtain rfl := List.mem_singleton.mp mem
  exact .tail _ (.tail _ (.tail _ (.head _)))

/-- The loop checks the stack that the last script left and returns. -/
theorem Ended.leaves (h : Ended j w link m t)
    (N : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop))
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (top : 48 ≤ w.a.top) (deep : 208 ≤ w.a.depth)
    (room : j.H.charge 24 + j.H.charge 24 ≤ j.H.room t.mem)
    (rules : ∀ heap, (∀ x, w.I x → heap x = t.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = t.mem x) →
      FinalCheck.Rules j.p j.pl.vm 1 heap clean) :
    Served j.p lib (Over j w link (turnWords j.pl) (TopTrue clean w.st.stack) m) t := by
  obtain ⟨items, eq, halted⟩ := h.halted
  rw [eq]
  exact halted.leaves N C top deep room rules

end BtcLean.Impl.ISA.RV64.Loop
