import BtcLean.Impl.ISA.LoopNewItem
import BtcLean.Impl.ISA.X86.AbstractLoop
import BtcLean.Impl.ISA.X86.EqualRun
import BtcLean.Impl.ISA.X86.EqualVerifyBlocks
import BtcLean.Impl.ISA.X86.StackAdopt

/-!
  # The equality opcodes in btcd's script loop on x86-64

  Checked claims:
  * btcd's function for OP_EQUAL does what the rule of the opcode says.
  * btcd's function for OP_EQUALVERIFY does what the rule of the opcode says. It
    returns an error for fewer than two items and for items that differ.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (castToBool)

variable {j : Job} {lib : Library} {d : Nat}

/-- btcd's OP_EQUAL. -/
theorem equal_runs (deep : 264 + d ≤ j.need ∧ 328 ≤ j.need)
    (fee : j.H.charge 24 ≤ j.fee ∧ j.H.charge 1 ≤ j.fee)
    (needs : ∀ (v : Visit) m, j.extra v.I m → EqualNeeds j.p lib j.H d v.I m) :
    Handles j lib btcdAMD64OpcodeEqualBase opcodeArgs 135 := by
  refine StackRuns.runs (rule := equalRule) ?_ (equal_rule _)
  intro v s op e
  have g := e.given
  have needs := needs v _ g.extra
  obtain ⟨items, o⟩ := e.opened (n := 40) needs.code (by decide)
  refine (EqualOp.equal_run o.enter needs deep e.args.2.2.2.2
    (by simpa using g.holds.engine.read.field 0 1 (by decide)) o.owned o.holds
    (fun x mem => o.stack.2.2.2 x mem) fee o.room).mono fun t ⟨back, out, spent⟩ => ⟨back, ?_⟩
  rw [e.run.stack] at spent
  rw [o.bytes]
  rcases items with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact g.answered out le_rfl le_rfl spent.spent
  · exact g.answered out le_rfl le_rfl spent.spent
  obtain ⟨r0, -, z, bytes, new, holds⟩ := out
  exact g.renewed (rest := rest) o.stack r0 (by rw [bytes]) (fun _ mem => .tail _ (.tail _ mem)) new
    holds le_rfl le_rfl spent.spent

/-- btcd's OP_EQUALVERIFY. -/
theorem equal_verify_runs (deep : 320 + d ≤ j.need ∧ 384 ≤ j.need)
    (code : ∀ (v : Visit) m, j.extra v.I m →
      Linked j.p v.I m (btcdAMD64OpcodeEqualVerifyBase, btcdAMD64OpcodeEqualVerify))
    (equal : ∀ (v : Visit) m, j.extra v.I m → EqualNeeds j.p lib j.H d v.I m)
    (verify : ∀ (v : Visit) m, j.extra v.I m → VerifyNeeds j.p lib j.H d v.I m)
    (named : ∀ (v : Visit) m, j.extra v.I m → Named j.p v.I m (record btcdAMD64OpcodesBase 136))
    (fee : ∀ (v : Visit) m, j.extra v.I m → j.H.charge 24 + j.H.charge 1 + (j.H.charge ((readLE m
      (record btcdAMD64OpcodesBase 136 + 16) 8).toNat + 7) + j.H.charge 24) ≤ j.fee) :
    Handles j lib btcdAMD64OpcodeEqualVerifyBase opcodeArgs 136 := by
  refine StackRuns.runs (rule := equalVerifyRule) ?_ (equal_verify_rule _)
  intro v s op e
  have g := e.given
  have text := code v _ g.extra
  have equal := equal v _ g.extra
  have user := equal.stack.slices.user
  have paid := fee v _ g.extra
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have room := o.room
  have canonical := o.enter.canonical
  have engine : RV64.Span j.p.readable j.pl.vm 1 := by
    simpa using g.holds.engine.read.field 0 1 (by decide)
  suffices Served j.p lib (fun t => Back s t ∧ Shuffled j.H (s.regs 4) j.pl.vm j.pl.main j.pl.rows
      40 j.fee s.mem (t.regs 0) t.mem (equalVerified items)) s by
    refine this.mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
    rw [e.run.stack] at out
    refine g.moved o.stack ?_ (fun ys => equal_verified_mem) le_rfl le_rfl out
    rw [o.bytes]
    exact equal_verified_rule _ _
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := EqualVerify.layout) (d := j.need - 48)
    o.enter (show 48 + (j.need - 48) ≤ j.need by omega) (by decide) o.owned o.holds
  refine .block (EqualVerify.asks b.stage text user (by omega) run e.args.1 e.args.2.2.2.2)
    fun u ⟨m, k, at_, r6⟩ => ?_
  have b1 := b.turn k
  have ⟨owned1, holds1⟩ := b1.object at_ (d := j.need - 56) (top := 48) (by omega) (by decide)
  have hidden := (at_.hidden b1.stage.kept.frame (by omega)).grown
  have grown1 := b1.stage.effect.grown.room
  have grown2 := hidden.room
  refine (EqualOp.equal_run (fee := j.H.charge 24 + j.H.charge 1)
    (at_.enter b1.stage.kept.frame equal.code (by omega) (by decide) (by decide)) equal (by omega)
    r6 engine owned1 holds1 (fun x mem => o.stack.2.2.2 x mem) (by omega) (by omega)).bind
    fun t ⟨back, out, spent⟩ => ?_
  have run := at_.back back
  have visited (ys : List Item) := b1.visit (ys := ys) at_ (by omega) spent
    (by simp [Segwit.Avoid, Layout.top]) (by decide)
  have stage := (visited []).1
  -- Fewer than two items.
  have short (few : equalVerified items = none) (bad : t.regs 0 ≠ 0) :
      Served j.p lib (fun t => Back s t ∧ Shuffled j.H (s.regs 4) j.pl.vm j.pl.main j.pl.rows 40
        j.fee s.mem (t.regs 0) t.mem (equalVerified items)) t := by
    refine .block (EqualVerify.fails (stage.forget (by simp)) text user canonical run bad)
      fun w ⟨run, same, r0⟩ => .done ?_
    rw [← same] at stage
    have ⟨back, spent⟩ := close stage run
    refine ⟨back, spent.spent.wider (fun _ mem => mem) (by omega), ?_⟩
    rw [few, r0]
    exact bad
  rcases items with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact short rfl out
  · exact short rfl out
  clear short
  obtain ⟨r0, -, z, bytes, ⟨J, new, seen⟩, holds⟩ := out
  have next := (visited _).2 holds
  refine Served.block (EqualVerify.passes next.stage text user (by omega) run r0)
    fun u' ⟨at2, a0, a3, a1⟩ => ?_
  -- The bytes of the answer are inputs of abstractVerify.
  let w : Visit := { v with I := fun y => v.I y ∨ J y }
  have extra : j.extra w.I t.mem := j.steady _ _ _ _ g.extra fun y mine =>
    ⟨.inl mine, next.stage.kept.frame.same y mine⟩
  have wide := b.adopt next fun y mine => ⟨(new y mine).1, fun old => (new y mine).2
    ((b1.stage.effect.grown.trans hidden).live y old)⟩
  have ⟨owned2, holds2⟩ := wide.object at2 (d := j.need - 56) (top := 32) (by omega) (by decide)
  have hidden2 := (at2.hidden next.stage.kept.frame (by omega)).grown.room
  have grown3 := next.stage.effect.grown.room
  have verify := verify w _ extra
  have paid2 := fee w _ extra
  have a0 : u'.regs 0 = record btcdAMD64OpcodesBase 136 := by rw [a0, op]
  have all : ∀ i ∈ z :: rest, i.At j.p w.I t.mem := fun i mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact item_kept seen fun y mine => ⟨.inr mine, rfl⟩
    exact item_kept (o.stack.2.2.2 i (.tail _ (.tail _ mem))) fun y mine =>
      ⟨.inl mine, next.stage.kept.frame.same y mine⟩
  refine (AbstractVerify.verify_run (fee := j.fee - (j.H.charge 24 + j.H.charge 1))
    (at2.enter wide.stage.kept.frame verify.code (by omega) (by decide) (by decide)) verify
    (by rw [a0]; exact named w _ extra) (by omega) (by rw [a3]) (by rw [a3]; exact engine) owned2
    holds2 all (by rw [a0]; omega) (by omega)).bind fun t' ⟨back, out, spent⟩ => ?_
  have run := at2.back back
  have ⟨stage, later⟩ := next.visit (ys := rest) at2 (by omega) spent
    (by simp [Segwit.Avoid, Layout.top]) (by decide)
  refine Served.block (EqualVerify.ends (stage.forget (by simp)) text user canonical run)
    fun q ⟨run, same, r0⟩ => .done ?_
  have ⟨back, spent⟩ := close (same ▸ stage) run
  refine ⟨back, spent.spent.wider (fun _ mem => mem) (by omega), ?_⟩
  by_cases equal : y.bytes = x.bytes
  · rw [AbstractVerify.Outcome, bytes, decide_eq_true equal, ite_eq_left (by decide)] at out
    rw [equalVerified, ite_eq_left equal, same]
    exact ⟨r0.trans out.1, out.2.2⟩
  rw [AbstractVerify.Outcome, bytes, decide_eq_false equal, ite_eq_right (by decide)] at out
  rw [equalVerified, ite_eq_right equal, r0, out.1]
  exact (by decide : btcdAMD64ErrorITabBase ≠ 0)

end BtcLean.Impl.ISA.X86.Loop
