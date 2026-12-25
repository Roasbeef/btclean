import BtcLean.Impl.ISA.RV64.FinalCheck
import BtcLean.Impl.ISA.RV64.LoopTurns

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
open BtcLean.Script (castToBool)

set_option maxRecDepth 100000

/-- The rule for the final stack: the top item is true, and with `clean` it is
the only one. -/
def TopTrue (clean : Bool) : List (List UInt8) → Prop
  | [] => False
  | x :: rest => castToBool x = true ∧ (clean = true → rest = [])

/-- The rule on the items of the memory. -/
theorem passes_iff {clean : Bool} {items : List Item} :
    Passes clean items ↔ TopTrue clean (items.map Item.bytes) := by
  cases items with
  | nil => exact Iff.rfl
  | cons x rest => simp [Passes, TopTrue]

/-- The loop returned to its caller. The result is nil if and only if the stack
meets the rule. -/
structure Left (j : Job) (w : Turn) (link : Word) (clean : Bool) (stack : List (List UInt8))
    (m : Memory) (t : State) : Prop where
  /-- The return address. -/
  pc : t.pc = link &&& ~~~1
  /-- The stack pointer. -/
  sp : t.regs 2 = w.a.sp + 24
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The verdict. -/
  verdict : t.regs 10 = 0 ↔ TopTrue clean stack
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (stretchWords j w) cost m t.mem

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {t : State} {link : Word}
  {S : Scripts} {clean : Bool}

/-- The loop checks the final stack and returns. -/
theorem Ended.leaves (h : Ended j w link m t) (N : TurnNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (top : 48 ≤ w.a.top) (deep : 208 ≤ w.a.depth)
    (room : j.H.charge 24 + j.H.charge 24 ≤ j.H.room t.mem)
    (rules : ∀ heap, (∀ x, w.I x → heap x = t.mem x) →
      (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = t.mem x) →
      FinalCheck.Rules j.p j.pl.vm 1 heap clean) :
    Served j.p lib (Left j w link clean w.st.stack m) t := by
  obtain ⟨pc, r, heap⟩ := t
  obtain ⟨pc, stack, thread, ⟨done, good⟩, hold, ready, spent, index⟩ := h
  dsimp only at pc stack thread done good hold spent index room rules
  subst pc
  have e : Engine j.p w.I j.ctx j.pl m := ready.holds.engine
  have wide := turn_spent (w := w) (advance_turn spent)
  obtain ⟨same, frame⟩ := ready.stretch wide
  have extra := j.steady _ _ _ heap ready.extra fun x mem => ⟨mem, same x mem⟩
  obtain ⟨⟨items, eq, st⟩, scripts⟩ := ready.advance_kept spent
  have loop := N.loop _ _ extra
  have whole := frame.held.base frame.held.read
  have area : Span j.p.readable w.a.sp 40 :=
    ⟨by have := whole.1; omega, fun i hi => whole.2 i (by omega)⟩
  refine Served.block (Rounds.checks loop.2.2 loop.1 done good stack area frame.aligned hold.2)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, self1, last1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 self1 last1 mem1
  subst pc1 mem1
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have old : Handler.Stage (ground j v m) v.a m := Holds.stage (v := v) ready.holds ready.frame
  have stage : Handler.Stage (ground j v m1) v.a m1 := old.rebase frame same spent.grown
  have calls : Calls (ground j v m1) w.a.depth btcdRV64CheckErrorConditionBase
      ⟨btcdRV64CheckErrorConditionBase, r1, m1⟩ := by
    refine ⟨rfl, by dsimp only; rw [link1]; decide, g1.trans thread, ?_⟩
    dsimp only
    rw [sp1]
    exact stage.enter le_rfl top
  have list := (ready.holds.still (j.pl.vm + 128, 40) (.head _)).after spent.grown
  have fields := (ready.holds.still (j.pl.vm + 384, 48)
    (.tail _ (.tail _ (.head _)))).after spent.grown
  have small : items.length ≤ 1000 := by
    have : w.st.stack.length + w.st.altStack.length ≤ 1000 := ready.small
    rw [eq, List.length_map] at this
    omega
  refine checkErrorCondition (clean := clean) (C v m1 extra) calls deep st small self1
    (fun heap one => ?_) room fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent2 judged => ?_
  · dsimp only at one last1 ⊢
    rw [sp1] at one
    rw [last1]
    have kept {o : Word} {n : Nat} (own : GoOwned j.p j.H w.a w.I o n m1) :
        ∀ x, Hits (o, n) x → heap x = m1 x := by
      intro x hit
      obtain ⟨i, lt, rfl⟩ := hit.offset
      exact one.kept _ (own.safe.2 i lt) nofun
    refine ⟨rules heap (fun x mem => one.kept x (frame.safe x mem) nofun) (kept fields), ?_⟩
    obtain ⟨i, at_, le, lim⟩ := index
    refine ⟨i, j.pl.count, ?_, ?_, by omega, le⟩
    · have := read_part (kept list) list.read.1 (off := 24) (k := 8)
        (show 24 + 8 ≤ 40 by decide)
      rw [BitVec.add_assoc] at this
      exact this.trans at_
    · have := read_part (kept list) list.read.1 (off := 8) (k := 8)
        (show 8 + 8 ≤ 40 by decide)
      rw [BitVec.add_assoc] at this
      refine this.trans ?_
      have := read_part scripts (e.read.field 128 24 (by decide)).1 (off := 8) (k := 8) (by decide)
      rw [BitVec.add_assoc] at this
      exact this.trans e.scripts.2
  dsimp only at pc2 sp2 g2 spent2 judged
  rw [link1] at pc2
  subst pc2
  rw [sp1] at spent2
  have own : GoOwned j.p j.H w.a w.I (j.pl.vm + 296) 8 m1 := stage.depth
  have more : GoSpent j.H w.a.sp (stretchWords j w) (j.H.charge 24 + j.H.charge 24) m1 m2 :=
    spent2.wider (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact List.mem_append_right _ (List.mem_of_getElem? (i := 1) rfl)) le_rfl
  obtain ⟨same2, frame2⟩ := ready.stretch (wide.trans more)
  have loop2 := N.loop _ _ (j.steady _ _ _ m2 ready.extra fun x mem => ⟨mem, same2 x mem⟩)
  have link2 : readLE m2 w.a.sp 8 = link := by
    have slot := frame.slot (off := 0) (k := 8) (by omega)
    have clear := (own.frame frame (show 0 + 8 ≤ w.a.top by omega)).flip
    rw [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at slot clear
    exact (spent2.read slot fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact clear).trans hold.1
  refine Served.block (Rounds.leaves loop2.2.2 loop2.1 (sp2.trans sp1)
    (slot_first 8 area frame.aligned (by decide) (by decide)) link2)
    fun t ⟨pc, sp, g, ten, mem⟩ => .done ⟨pc, sp, g.trans (g2.trans (g1.trans thread)), ?_, _, by
      rw [mem]; exact wide.trans more⟩
  rw [ten, eq, ← passes_iff]
  rcases judged with ⟨yes, zero, _, _⟩ | ⟨no, some⟩
  · exact ⟨fun _ => yes, fun _ => zero⟩
  · exact ⟨fun zero => absurd zero some, fun yes => absurd yes no⟩

end BtcLean.Impl.ISA.RV64.Loop
