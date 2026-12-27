import BtcLean.Impl.ISA.LoopShuffle
import BtcLean.Impl.ISA.X86.LockTimeCode
import BtcLean.Impl.ISA.X86.LoopLeaf
import BtcLean.Impl.ISA.X86.NumberRead
import BtcLean.Impl.ISA.X86.SequenceCode
import BtcLean.Impl.ISA.X86.StackCall
import BtcLean.Impl.ISA.X86.StackEntry

/-!
  # btcd's timelock opcodes on x86-64

  The theorems here are about the functions for OP_CHECKLOCKTIMEVERIFY and
  OP_CHECKSEQUENCEVERIFY of the pinned btcd binary, from their entry to their
  return.

  Checked claims:
  * Without its script flag such a function returns nil and changes nothing.
  * With the flag it returns nil and keeps the stack if the Script rule passes.
    It returns an error exactly when the rule fails: for an empty stack, for a
    number of more than five bytes, for a negative number and for an unsatisfied
    lock time.
-/

namespace BtcLean.Impl.ISA.X86.Timelock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script BtcLean.Script.Interpreter

variable {lib : Library} {base bit : Word} {img : Array (BitVec 8)} {off d : Nat}
  {exits : List Nat} {passes : Nat → Nat → Nat → Int → Bool}

/-- A timelock opcode does what its rule on the main stack says. -/
theorem time_run {j : Job} {op : UInt8} {on : Bool} {check : Int → Bool}
    (code : ∀ I m, Linked j.p I m (base, img) → Canonical j.p →
      TimeCode j.p j.H I m base bit passes off exits)
    (known : ∀ v m, Given j v m → Linked j.p v.I m (base, img) ∧
      NumberRead.Needs j.p lib j.H d v.I m ∧
      ∀ now, (∀ x, v.I x → now x = m x) → ∃ i lock version sequence,
        TimeWords j.p now j.pl.vm i lock version sequence ∧ check = passes lock version sequence)
    (flag : Spend.flagWord j.ctx.flags &&& bit = if on then bit else 0) (some' : bit ≠ 0)
    (fee : 2 * j.H.charge 24 ≤ j.fee) (deep : 136 + d ≤ j.need) :
    StackRuns j lib base opcodeArgs op fun _ => timeStack on check := by
  rintro v s rfl e
  obtain ⟨text, needs, words⟩ := known v s.mem e.given
  have user := e.user
  have ready := code _ _ text user
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have g := e.given.stage
  have canonical := o.enter.canonical
  have room := o.room
  obtain ⟨sp, at_, run, b, close⟩ := StackStage.place (L := layout) (d := j.need - 72)
    o.enter (by dsimp only; omega) (by dsimp only) o.owned o.holds
  have some8 : 8 ≤ j.need - 72 := by omega
  have enough (cost : Nat) (le : cost ≤ 2) : cost * j.H.charge 24 ≤ 2 * j.H.charge 24 :=
    Nat.mul_le_mul_right _ le
  -- The function returned nil, and the stack is as before.
  have good {t : State} {l : Fields} {cost : Nat}
      (run : Runs (readLE s.mem (s.regs 4) 8) (sp + word 80) (s.regs 14) t)
      (last : StackStage j.p j.H layout (ranges (j.pl.vm + 288) j.pl.main j.pl.rows) sp (s.regs 14)
        (j.need - 72) v.I s.mem s.mem (j.pl.vm + 288) j.pl.main j.pl.rows l cost items t.mem)
      (le : cost ≤ 2 * j.H.charge 24) (err : t.regs 0 = 0)
      (rule : timeStack on check v.st.stack = .ok v.st.stack) : Back s t ∧
        StackAfter j v s.mem (timeStack on check v.st.stack) (t.regs 0) t.mem := by
    have ⟨back, effect⟩ := close last.stage run
    refine ⟨back, e.given.moved (r := some items) (n := 40) (cost := cost) o.stack
      (by rw [rule, o.bytes]; rfl) (fun _ eq _ mem => Option.some.inj eq ▸ mem) le_rfl
      (le.trans fee) ⟨?_, err, last.holds⟩⟩
    rw [← e.run.stack]
    exact ⟨effect.grown, effect.kept⟩
  -- The function returned an error.
  have wrong {t : State} {l : Fields} {cost : Nat} {ys : List Item}
      (run : Runs (readLE s.mem (s.regs 4) 8) (sp + word 80) (s.regs 14) t)
      (last : StackStage j.p j.H layout (ranges (j.pl.vm + 288) j.pl.main j.pl.rows) sp (s.regs 14)
        (j.need - 72) v.I s.mem s.mem (j.pl.vm + 288) j.pl.main j.pl.rows l cost ys t.mem)
      (le : cost ≤ 2 * j.H.charge 24) (err : t.regs 0 ≠ 0)
      (rule : (timeStack on check v.st.stack).toOption = none) : Back s t ∧
        StackAfter j v s.mem (timeStack on check v.st.stack) (t.regs 0) t.mem := by
    have ⟨back, effect⟩ := close last.stage run
    refine ⟨back, e.given.moved (r := none) (n := 40) (cost := cost) o.stack
      (by rw [rule]; rfl) nofun le_rfl (le.trans fee) ⟨?_, err⟩⟩
    rw [← e.run.stack]
    exact ⟨effect.grown, effect.kept⟩
  -- The function makes an error of its own.
  have refuses {exits' : List Nat} (sub : ∀ x ∈ exits', x ∈ 138 :: exits) {t : State} {l : Fields}
      {cost : Nat} (last : StackStage j.p j.H layout (ranges (j.pl.vm + 288) j.pl.main j.pl.rows) sp
        (s.regs 14) (j.need - 72) v.I s.mem s.mem (j.pl.vm + 288) j.pl.main j.pl.rows l cost items
          t.mem)
      (le : cost ≤ j.H.charge 24) (rule : (timeStack on check v.st.stack).toOption = none)
      (run : Refuses j.p j.H v.I s.mem base exits' sp (s.regs 14) (readLE s.mem (s.regs 4) 8)
        (j.need - 72) 0 t.mem t) :
      Served j.p lib (fun t => Back s t ∧
        StackAfter j v s.mem (timeStack on check v.st.stack) (t.regs 0) t.mem) t := by
    refine Served.block run fun u ⟨x, mem, m, c, ptr, len, k, at1, u0, u3⟩ => ?_
    have left : j.H.room s.mem ≤ j.H.room t.mem + cost := last.stage.effect.grown.room
    have two := enough 2 le_rfl
    have error : Spend.ErrorAt m (sp + word 40) c ptr len :=
      ⟨known% k 40 8 c, by rw [BitVec.add_assoc]; exact known% k 48 8 ptr,
        by rw [BitVec.add_assoc]; exact known% k 56 8 len⟩
    refine k.box needs.boxes at1 needs.box (off := 40) (by omega) (ready.canonical.2 x (sub x mem))
      needs.type u0 u3 (by decide) (by decide) error (by omega)
      (by simp [Segwit.Avoid, Layout.top]) (by decide) fun w run3 k3 _ => ?_
    refine Served.block (ready.refused (sub x mem) k3 (by field_mem) canonical run3)
      fun y ⟨run4, same, err⟩ => .done ?_
    have b3 := last.turn k3
    rw [← same] at b3
    exact wrong run4 b3 (by omega) err rule
  have nil : UserSpan j.p.readable j.pl.vm 4 := user.read (by
    have := g.read.field 0 4 (by decide)
    rwa [BitVec.add_zero] at this)
  have fixed : Span v.I j.pl.vm 4 := by
    have := (e.given.holds.engine.fixed (j.pl.vm, 128) (by simp [Loop.fixedWords])).field 0 4
      (by simp)
    rwa [BitVec.add_zero] at this
  refine .block (ready.opens b.stage.kept run e.args.2.2.2.2 nil fixed
    e.given.holds.engine.flags) fun t1 ⟨k1, run1, engine1, flags1⟩ => ?_
  rw [flag] at run1
  have b1 := b.turn k1
  cases on with
  | false =>
    rw [ite_eq_left (by rfl)] at run1
    refine .block (ready.skip k1 (by field_mem) canonical run1 (by
      rw [flags1]
      exact flagWord_quiet _)) fun t ⟨run2, mem, err⟩ => .done (good run2 (mem ▸ b1) (by omega) err
        rfl)
  | true =>
  rw [ite_eq_right (by simpa using some')] at run1
  refine .block (ready.keep k1.rebase run1 engine1) fun t2 ⟨k2, run2, engine2⟩ => ?_
  have b2 := b1.turn k2
  have deepAt : UserSpan j.p.readable (j.pl.vm + 296) 8 :=
    user.read (g.read.field 296 8 (by decide))
  cases items with
  | nil =>
    refine refuses (cost := 0) (by simp) b2 (Nat.zero_le _) (by rw [o.bytes]; rfl)
      (ready.empty b2.stage.kept.rebase some8 run2 engine2 deepAt ?_)
    have := b2.holds.count
    rwa [BitVec.add_assoc] at this
  | cons x rest =>
  have few := o.few
  have wide : j.pl.rows < 2 ^ 31 := e.given.holds.engine.short
  rw [List.length_cons] at few
  refine .block (ready.peek (n := rest.length) (main := j.pl.main) (ptr := x.ptr)
    (cap := word x.cap) (len := word x.bytes.length) b2.stage.kept.rebase some8 run2 engine2
    (user.read (g.read.field 288 32 (by decide))) b2.holds.table ?_ (by omega) ?_ ?_ ?_)
    fun u ⟨at3, u0, u3, u6, u7⟩ => ?_
  · have := b2.holds.count
    rwa [BitVec.add_assoc, List.length_cons] at this
  · exact user.read (b2.owned.array.read.field (24 * rest.length) 24 (by omega))
  · have := b2.holds.rows.1
    rwa [Nat.zero_add] at this
  · have lax : Span v.I (j.pl.vm + 312) 1 := by
      have := g.fixed.2.field 8 1 (by decide)
      rwa [BitVec.add_assoc] at this
    exact (b2.stage.kept.frame.read lax).trans g.header.2.2
  have item := o.stack.2.2.2 x (.head _)
  have frame := b2.stage.kept.frame
  have enter := at3.enter frame needs.code (d := j.need - 80) (slots := 48) (by omega) (by decide)
    ready.canonical.1
  have left := b2.stage.effect.grown.room
  have hidden := (at3.hidden frame some8).grown.room
  have two := enough 2 le_rfl
  refine (makeNumber_run (limit := 5) (bytes := x.bytes) enter needs (by omega) ?_ (fun i hi => ?_)
    u3 (by have := item.2.2.1; omega) u6 le_rfl u7 (by omega)).bind
    fun w ⟨back, parsed, effect⟩ => ?_
  · rw [u0]
    exact .input enter.frame (item.1.mono fun _ h => h.1) (item.1.mono fun _ h => h.2)
  · rw [u0, enter.frame.same _ (item.1.2 i hi).2]
    exact item.2.1 i hi
  have b3 := b2.calm at3 some8 effect (by simp [Segwit.Avoid, Layout.top]) (by decide)
  have run3 := at3.back back
  have rule : timeStack true check v.st.stack = match ScriptNum.read false 5 x.bytes with
      | none => .error .invalidNumber
      | some n => if n < 0 then .error .negativeLockTime
        else if check n then .ok v.st.stack else .error .unsatisfiedLockTime := by
    rw [o.bytes]
    rfl
  cases eq : ScriptNum.read false 5 x.bytes with
  | none =>
    unfold Parsed at parsed
    rw [eq] at parsed rule
    refine Served.block (ready.bad b3.stage.kept.rebase (by field_mem) canonical run3 parsed)
      fun y ⟨run4, same, err⟩ => .done ?_
    rw [← same] at b3
    exact wrong run4 b3 (by omega) err (by rw [rule]; rfl)
  | some n =>
  unfold Parsed at parsed
  rw [eq] at parsed rule
  obtain ⟨value, fine⟩ := parsed
  have small : n.natAbs < 2 ^ 39 := by
    have := ScriptNum.abs_lt_of_read_eq_some eq
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  dsimp only at rule
  have one := enough 1 (by decide)
  by_cases low : n < 0
  · rw [ite_eq_left low] at rule
    exact refuses (fun _ h => .tail _ h) b3 (by omega) (by rw [rule]; rfl)
      (ready.negative b3.stage.kept.rebase some8 run3 fine value small low)
  rw [ite_eq_right low] at rule
  obtain ⟨i, lock, version, sequence, seen, rfl⟩ := words w.mem b3.stage.kept.frame.same
  cases pass : passes lock version sequence n with
  | false =>
    rw [pass, ite_eq_right Bool.false_ne_true] at rule
    exact refuses (fun _ h => .tail _ h) b3 (by omega) (by rw [rule]; rfl)
      (ready.refuse b3.stage.kept.rebase some8 run3 fine value small (by omega) seen pass)
  | true =>
    rw [pass, ite_eq_left rfl] at rule
    refine Served.block (ready.accept b3.stage.kept.rebase canonical run3 fine value small
      (by omega) seen pass) fun y ⟨run4, same, err⟩ => .done ?_
    rw [← same] at b3
    exact good run4 b3 (by omega) err rule


/-- The code of the opcode function and of its callees is linked, and the engine
holds the transaction of the spend. -/
def Known (j : Job) (lib : Library) (d : Nat) (spend : SpendContext) (base : Word)
    (code : Array (BitVec 8)) : Prop :=
  ∀ v m, Given j v m → Linked j.p v.I m (base, code) ∧ NumberRead.Needs j.p lib j.H d v.I m ∧
    TimeGiven j.p v.I spend j.ctx.checker j.pl.vm m

variable {j : Job} {spend : SpendContext}

/-- OP_CHECKLOCKTIMEVERIFY from entry to return. -/
theorem checkLockTimeVerify_runs
    (known : Known j lib d spend btcdAMD64OpCheckLockTimeVerifyBase btcdAMD64OpCheckLockTimeVerify)
    (fee : 2 * j.H.charge 24 ≤ j.fee) (deep : 136 + d ≤ j.need) :
    Handles j lib btcdAMD64OpCheckLockTimeVerifyBase opcodeArgs 0xb1 := by
  refine (time_run (fun _ _ text user => LockTime.code text user) (fun v m given => ?_)
    (flagWord_lockTime _) (by decide) fee deep).runs lockTime_stack
  obtain ⟨text, needs, time⟩ := known v m given
  refine ⟨text, needs, fun now same => ?_⟩
  obtain ⟨lock, version, sequence, words, check, -⟩ := time.words same
  exact ⟨_, lock, version, sequence, words, check⟩

/-- OP_CHECKSEQUENCEVERIFY from entry to return. -/
theorem checkSequenceVerify_runs
    (known : Known j lib d spend btcdAMD64OpCheckSequenceVerifyBase btcdAMD64OpCheckSequenceVerify)
    (fee : 2 * j.H.charge 24 ≤ j.fee) (deep : 136 + d ≤ j.need) :
    Handles j lib btcdAMD64OpCheckSequenceVerifyBase opcodeArgs 0xb2 := by
  refine (time_run (fun _ _ text user => Sequence.code text user) (fun v m given => ?_)
    (flagWord_sequence _) (by decide) fee deep).runs sequence_stack
  obtain ⟨text, needs, time⟩ := known v m given
  refine ⟨text, needs, fun now same => ?_⟩
  obtain ⟨lock, version, sequence, words, -, check⟩ := time.words same
  exact ⟨_, lock, version, sequence, words, check⟩

end BtcLean.Impl.ISA.X86.Timelock
