import BtcLean.Impl.ISA.X86.OpIfStore

/-!
  # btcd's OP_IF and OP_NOTIF on x86-64

  Both functions open a conditional. In a branch that runs they take the value
  from the main stack. In a tapscript the value must be empty or the byte 1. In
  a branch that does not run they leave the stack alone, and the new branch does
  not run either.

  Checked claim: for every state of the loop, opcodeIf and opcodeNotIf do what
  the Script rule says for OP_IF and OP_NOTIF.
-/

namespace BtcLean.Impl.ISA.X86.OpIf

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (Handles opcodeArgs)
open BtcLean.Script (Opcode castToBool)

set_option maxRecDepth 32768

variable {j : Job} {lib : Library} {op : UInt8} {base : Word} {code : Array (BitVec 8)}
  {neg : Bool} {join next d : Nat}

/-- The two functions do what the Script rule says for OP_IF and OP_NOTIF. -/
theorem opens_runs (blocks : Blocks base code neg join next) (kind : Opcode.ofByte op = .opIf neg)
    (known : ∀ I m, j.extra I m → Known j.p lib j.H d I m base code)
    (deep : 320 + d ≤ j.need ∧ 384 ≤ j.need)
    (fee : ∀ k ≤ 2 * j.ctx.script.length + 1024,
      j.H.charge 24 + j.H.charge (8 * k) ≤ j.fee) :
    Handles j lib base opcodeArgs op := by
  rintro v s rfl e
  have g := e.given
  have k := known _ _ g.extra
  have user := e.user
  have big := g.area.1
  have top := g.area.2
  have canonical := e.canonical
  obtain ⟨items, o⟩ := e.opened (n := 40) k.self (by decide)
  obtain ⟨sp, eq, run, b, -⟩ := StackStage.place (L := layout) (d := j.need - 80) o.enter
    (show 80 + (j.need - 80) ≤ j.need by omega) (by decide) o.owned o.holds
  rw [e.run.stack] at eq b
  rw [e.run.thread] at b run
  subst eq
  have seen : ∀ x ∈ items, x.At j.p v.I s.mem := o.stack.2.2.2
  have engine := g.holds.engine
  have few : v.st.conditions.length < 2 ^ 31 := by
    have := g.nested
    have := g.position.2
    have := g.next.2
    have := engine.size.2.2
    omega
  obtain ⟨line, fits, small, words⟩ := g.holds.conditions
  obtain ⟨base_, len, size⟩ := g.holds.record
  have source {o : Word} {n : Nat} (own : GoOwned j.p j.H v.a v.I o n s.mem) :
      Source j.p j.H ⟨v.a.sp - word 80, j.need - 80, layout.top⟩ s.mem o n :=
    (Source.owned own).callee (k := 80) g.frame.held (by omega)
      (show 80 + 8 + 40 ≤ 80 + v.a.top by omega)
  have own7 := source (g.holds.owned (v.conds, 8 * v.room) (by simp [cells]))
  have part {P : Word → Prop} (span : Span P v.conds (8 * v.room)) :
      Span P v.conds (8 * v.st.conditions.length) := by
    simpa using span.field 0 (8 * v.st.conditions.length) (by omega)
  refine .block (blocks.opens k.self user (by omega) b.stage.kept run e.args.2.2.2.2 engine.read
    (source (g.holds.owned (j.pl.vm + 352, 24) (by simp [cells, openWords])))
    ⟨part own7.1, part own7.2.1, part own7.2.2⟩ (by omega) base_ len words)
    fun u ⟨m1, k1, way⟩ => ?_
  have b1 := b.turn k1
  have back {t : State} {out : Except Script.ScriptError Script.ExecState} {w : Word}
      (h : Runs (readLE s.mem v.a.sp 8) (v.a.sp + 8) v.g t) (zero : t.regs 0 = w)
      (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = out)
      (after : After j v s.mem out w t.mem) : Back s t ∧
        After j v s.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st) (t.regs 0) t.mem := by
    refine ⟨?_, by rwa [rule, zero]⟩
    unfold Back
    rwa [e.run.stack, e.run.thread]
  cases runs : v.st.conditions.all id with
  | false =>
    rw [runs, ite_eq_right (by decide)] at way
    obtain ⟨run1, same, self, new⟩ := way
    rw [← same] at b1
    refine (ends (c := false) g k blocks (depth := j.need - 80) (by omega) (by omega) canonical b1
      o.bytes seen run1 self (new.trans ?_) fun n le => ?_).mono fun t ⟨run2, zero, after⟩ =>
        back run2 zero (if_skipped kind runs) after
    · unfold condWord
      rw [runs]
      rfl
    have := fee n le
    omega
  | true =>
    rw [runs, ite_eq_left rfl] at way
    obtain ⟨at1, r0⟩ := way
    have some' : 8 ≤ j.need - 80 := by omega
    have cost := fee 0 (by omega)
    have room := o.room
    have ⟨owned1, holds1⟩ := b1.object at1 (d := j.need - 88) (top := 16) (by omega) (by decide)
    have hidden := at1.hidden b1.stage.kept.frame some'
    have effect := b1.stage.effect.trans (hidden.mono nofun)
    have enter := at1.enter (slots := 16) b1.stage.kept.frame k.pop (d := j.need - 88) (by omega)
      (by decide) blocks.canonical.1
    have input {o : Word} {n : Nat} (own : Source j.p j.H ⟨v.a.sp - word 80, j.need - 80,
        layout.top⟩ s.mem o n) : Source j.p j.H ⟨u.regs 4, j.need - 88, 16⟩ u.mem o n := by
      rw [at1.1.stack]
      have own : Source j.p j.H ⟨v.a.sp - word 80, j.need - 80, layout.top⟩ u.mem o n :=
        ⟨own.1, own.2.1.mono fun _ x => x.grown effect.grown, own.2.2⟩
      exact own.callee (k := 8) b1.stage.kept.frame.held
        (show 8 + (j.need - 88) ≤ j.need - 80 by omega) (show 16 ≤ 8 + (80 + 8 + 40) by decide)
    have low : Span j.p.readable j.pl.vm 4 := by simpa using engine.read.field 0 4 (by decide)
    have flags : Span v.I j.pl.vm 4 := by
      simpa using (engine.fixed (j.pl.vm, 128) (by simp [fixedWords])).field 0 4
        (show 0 + 4 ≤ 128 by decide)
    refine (IfPop.if_run enter k.pop k.bool k.needs (d := d) (by omega) r0 rfl
      (input ((Source.input g.frame low flags).callee (k := 80) g.frame.held (by omega)
        (show 80 + 8 + 40 ≤ 80 + v.a.top by omega)))
      (input ?_) (if_marks g kind (if_quiet g (spent_so_far g (by omega) effect))) owned1 holds1
      seen
      (by have := effect.grown.room; omega)).bind fun t ⟨back1, out, change⟩ => ?_
    · have own := source (g.holds.still (j.pl.vm + 384, 48) (by simp [stillWords]))
      have part {P : Word → Prop} (span : Span P (j.pl.vm + 384) 48) :
          Span P (j.pl.vm + 384) 16 := by simpa using span.field 0 16 (by decide)
      exact ⟨part own.1, part own.2.1, part own.2.2⟩
    have run2 := at1.back back1
    have next {ys : List Item} := b1.visit (ys := ys) at1 some' change (of_decide_eq_true rfl)
      (by decide)
    have refuse {f : Script.ScriptError} (bad : t.regs 3 ≠ 0)
        (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error f) :
        Served j.p lib (fun t => Back s t ∧
          After j v s.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st) (t.regs 0) t.mem) t := by
      have b2 := (next (ys := [])).1
      refine Served.block (blocks.refuses k.self user canonical b2.kept run2 bad)
        fun z ⟨run3, same, err⟩ => .done (back ?_ err rule ⟨?_, bad⟩)
      · rwa [show word 88 = word 80 + 8 by decide, ← BitVec.add_assoc, BitVec.sub_add_cancel]
          at run3
      rw [same]
      exact (spent_so_far g (by omega) b2.effect).wider (by simp [cells, openWords]) (by omega)
    cases items with
    | nil => exact refuse out (if_empty kind runs o.bytes)
    | cons x ys =>
      rcases out with ⟨wide, bad⟩ | ⟨fine, value, nil, stack⟩
      · exact refuse bad (if_wide kind runs o.bytes ⟨of_decide_eq_true wide.1, wide.2⟩)
      have b2 := next.2 stack
      refine Served.block (blocks.takes (b := castToBool x.bytes) k.self user b2.stage.kept run2 nil
        (value.trans ?_)) fun z ⟨run3, same, self, new⟩ => ?_
      · cases castToBool x.bytes <;> rfl
      rw [← same] at b2
      refine (ends (c := if neg then !castToBool x.bytes else castToBool x.bytes) g k blocks
        (depth := j.need - 80) (by omega) (by omega) canonical b2 rfl
        (fun y mem => seen y (.tail _ mem)) run3 self (new.trans ?_) fun n le => ?_).mono
          fun t ⟨run4, zero, after⟩ => back run4 zero (if_taken kind runs o.bytes
            fun no => fine ⟨decide_eq_true no.1, no.2⟩) after
      · unfold condWord
        rw [runs]
        rfl
      have := fee n le
      omega

/-- opcodeIf does what the Script rule says for OP_IF. -/
theorem opcodeIf_runs
    (known : ∀ I m, j.extra I m → Known j.p lib j.H d I m btcdAMD64OpIfBase btcdAMD64OpIf)
    (deep : 320 + d ≤ j.need ∧ 384 ≤ j.need) (fee : ∀ k ≤ 2 * j.ctx.script.length + 1024,
      j.H.charge 24 + j.H.charge (8 * k) ≤ j.fee) :
    Handles j lib btcdAMD64OpIfBase opcodeArgs 99 :=
  opens_runs if_code (by decide) known deep fee

/-- opcodeNotIf does what the Script rule says for OP_NOTIF. -/
theorem opcodeNotIf_runs
    (known : ∀ I m, j.extra I m → Known j.p lib j.H d I m btcdAMD64OpNotIfBase btcdAMD64OpNotIf)
    (deep : 320 + d ≤ j.need ∧ 384 ≤ j.need) (fee : ∀ k ≤ 2 * j.ctx.script.length + 1024,
      j.H.charge 24 + j.H.charge (8 * k) ≤ j.fee) :
    Handles j lib btcdAMD64OpNotIfBase opcodeArgs 100 :=
  opens_runs not_code (by decide) known deep fee

end BtcLean.Impl.ISA.X86.OpIf
