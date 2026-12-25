import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.RV64.LockTimeCode
import BtcLean.Impl.ISA.RV64.LoopLeaf
import BtcLean.Impl.ISA.RV64.NumberRead
import BtcLean.Impl.ISA.RV64.SequenceCode

/-!
  # btcd's timelock opcodes on RV64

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

namespace BtcLean.Impl.ISA.RV64.Timelock

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Given Job Visit)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Loop (Runs StackRuns opcodeArgs)
open BtcLean.Impl.ISA.Segwit (covers)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script BtcLean.Script.Interpreter

variable {G : Ground} {lib : Library} {out : State → Prop} {m heap : Memory}
  {base f link bit : Word} {img : Array (BitVec 8)} {off d : Nat} {exits : List Nat}
  {passes : Nat → Nat → Nat → Int → Bool} {items : List Item}

/-- What a timelock opcode needs besides its own code. -/
structure TimeNeeds (G : Ground) (lib : Library) : Prop where
  /-- The number parser. -/
  number : Linked G.p G.I G.start (btcdRV64MakeScriptNumBase, btcdRV64MakeScriptNum)
  /-- The conversion of errors. -/
  box : BoxCode G lib

/-- Bit 2 of the flag word is a policy flag, and it is clear. -/
theorem flagWord_quiet (flags : Script.Flags) : Spend.flagWord flags &&& 4 = 0 := by
  cases flags
  decide +revert +kernel

/-- Bit 3 is CHECKLOCKTIMEVERIFY. -/
theorem flagWord_lockTime (flags : Script.Flags) :
    Spend.flagWord flags &&& 8 = if flags.checkLockTimeVerify then 8 else 0 := by
  cases flags
  decide +revert +kernel

/-- Bit 4 is CHECKSEQUENCEVERIFY. -/
theorem flagWord_sequence (flags : Script.Flags) :
    Spend.flagWord flags &&& 16 = if flags.checkSequenceVerify then 16 else 0 := by
  cases flags
  decide +revert +kernel

/-- An untouched stack is an answer. -/
theorem kept_answer (st : Items G items heap) :
    Answer G m (.ok (items.map Item.bytes)) 0 heap := by
  refine ⟨rfl, fun _ => False, items, fun _ none => none.elim, rfl, ?_⟩
  unfold Items at st
  simpa only [or_false] using st

/-- The rest of a timelock opcode after the number parser. -/
theorem check_run (code : TimeCode G.p base img bit passes off exits)
    (text : Linked G.p G.I G.start (base, img)) (box : BoxCode G lib)
    {r : Nat → Word} {x : Item} {rest : List Item} {i lock version sequence : Nat}
    (even : link &&& ~~~1 = link) (sp : r 2 = f) (g : r 27 = G.g)
    (b : Body G f d 72 40 [] m (G.H.charge 24) [(112, G.vm), (0, link)] heap)
    (st : Items G (x :: rest) heap) (value : Parsed 5 x.bytes (r 10) (r 11))
    (words : TimeWords G.p heap G.vm i lock version sequence)
    (room : 2 * G.H.charge 24 ≤ G.H.room m)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f + word 72 → t.regs 27 = G.g →
      GoSpent G.H (f + word 72) [(f + word 80, 40)] (2 * G.H.charge 24) m t.mem →
      Answer G m (timeStack true (passes lock version sequence) ((x :: rest).map Item.bytes))
        (t.regs 10) t.mem →
      Served G.p lib out t) : Served G.p lib out ⟨base + word 182, r, heap⟩ := by
  have fr := b.stage.frame
  have image := text.now fr
  obtain ⟨read, write, align⟩ := b.low
  have own := b.words.get (off := 112) rfl
  have home := b.words.get (off := 0) rfl
  rw [show f + word 0 = f from BitVec.add_zero _] at home
  have load : DataAccess G.p.readable f 8 := by
    simpa [word] using fr.load (off := 0) (by dsimp only; omega) rfl
  have fail (run : Refuses G.p base exits 48 ⟨base + word 182, r, heap⟩)
      (none : ∀ s, timeStack true (passes lock version sequence)
        ((x :: rest).map Item.bytes) ≠ .ok s) :
      Served G.p lib out ⟨base + word 182, r, heap⟩ := by
    refine b.refuse (link := link) box sp g run (fun e exit => code.even.2 e (.tail _ exit))
      (by decide) (by decide) (by decide) (by decide) rfl (by simp) (by omega) ?_ ?_
    · intro e exit q h stack _ b1
      obtain ⟨read, _, align⟩ := b1.low
      have home := b1.words.get (off := 0) rfl
      rw [show f + word 0 = f from BitVec.add_zero _] at home
      exact code.refused exit (text.now b1.stage.frame) stack home even read align
    · intro t pc sp g b1 err
      refine k t pc sp g (b1.spent.wider (fun _ h => h) (by omega)) ?_
      cases eq : timeStack true (passes lock version sequence) ((x :: rest).map Item.bytes) with
      | ok s => exact absurd eq (none s)
      | error e => exact err
  cases eq : ScriptNum.read false 5 x.bytes with
  | none =>
    unfold Parsed at value
    rw [eq] at value
    refine .block (code.bad image sp value home even load) fun t ⟨pc, sp, g', err, mem⟩ =>
      k t pc sp (g'.trans g) ?_ ?_
    · rw [mem]
      exact b.spent.wider (fun _ h => h) (by omega)
    simp only [timeStack, List.map_cons, eq]
    exact err
  | some n =>
  unfold Parsed at value
  rw [eq] at value
  obtain ⟨ten, fine⟩ := value
  have small : n.natAbs < 2 ^ 39 := by
    have := ScriptNum.abs_lt_of_read_eq_some eq
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  by_cases low : n < 0
  · exact fail (code.negative image sp fine ten small low read write align) fun s => by
      simp [timeStack, eq, low]
  cases pass : passes lock version sequence n with
  | false =>
    exact fail (code.refuse image sp fine ten small (by omega) own words pass read write align)
      fun s => by simp [timeStack, eq, low, pass]
  | true =>
    refine .block (code.accept image sp fine ten small (by omega) own words pass home even read
      align) fun t ⟨pc, sp, g', err, mem⟩ => k t pc sp (g'.trans g) ?_ ?_
    · rw [mem]
      exact b.spent.wider (fun _ h => h) (by omega)
    have rule : timeStack true (passes lock version sequence) ((x :: rest).map Item.bytes) =
        .ok ((x :: rest).map Item.bytes) := by
      simp [timeStack, eq, low, pass]
    rw [rule, err, mem]
    exact kept_answer st

/-- The rest of a timelock opcode after the test of its flag. -/
theorem flag_run (code : TimeCode G.p base img bit passes off exits)
    (text : Linked G.p G.I G.start (base, img)) (needs : TimeNeeds G lib)
    {r : Nat → Word} {check : Int → Bool} (deep : 48 ≤ d)
    (even : link &&& ~~~1 = link) (sp : r 2 = f) (g : r 27 = G.g) (engine : r 14 = G.vm)
    (b : Body G f d 72 40 [] m 0 [(0, link)] heap) (st : Items G items heap)
    (bound : items.length ≤ 1000)
    (words : ∀ now, (∀ x, G.I x → now x = G.start x) → ∃ i lock version sequence,
      TimeWords G.p now G.vm i lock version sequence ∧ check = passes lock version sequence)
    (room : 2 * G.H.charge 24 ≤ G.H.room m)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f + word 72 → t.regs 27 = G.g →
      GoSpent G.H (f + word 72) [(f + word 80, 40)] (2 * G.H.charge 24) m t.mem →
      Answer G m (timeStack true check (items.map Item.bytes)) (t.regs 10) t.mem →
      Served G.p lib out t) : Served G.p lib out ⟨base + word 58, r, heap⟩ := by
  have load {heap : Memory} {l : List (Nat × Word)} {cost : Nat}
      (b : Body G f d 72 40 [] m cost l heap) (home : l.lookup 0 = some link) :
      readLE heap f 8 = link := by
    simpa [word] using b.words.get home
  obtain ⟨read, write, align⟩ := b.low
  refine .block (code.keep (text.now b.stage.frame) sp read write align)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, engine1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 engine1 mem1
  subst pc1
  rw [engine] at mem1 engine1
  have cover : covers [(0, 72), (72 + 8, 40)] [(112, 8, G.vm)] = true := rfl
  have b1 : Body G f d 72 40 [] m 0 [(112, G.vm), (0, link)] m1 := by
    rw [mem1]
    exact b.puts (by decide) cover rfl
  have st1 : Items G items m1 := by
    rw [mem1]
    exact b.puts_items (by decide) cover st
  have fr1 := b1.stage.frame
  have g1' : r1 27 = G.g := g1.trans g
  have less := b1.spent.grown.room
  have lined := b1.stage.lined
  have deepAt : DataAccess G.p.readable (G.vm + 296) 8 :=
    ⟨by have := b1.stage.read.1; rw [BitVec.toNat_add]; simp; omega, b1.stage.depth.read⟩
  cases items with
  | nil =>
    refine b1.refuse (link := link) needs.box sp1 g1' (code.empty (text.now fr1) sp1
      (by rw [engine1]; exact deepAt) (by rw [engine1]; exact st1.1) read write align)
      (fun e exit => code.even.2 e (by simp_all)) (by decide) (by decide) (by decide) (by decide)
      rfl (by simp) (by omega) ?_ ?_
    · intro e exit q h stack _ b2
      obtain rfl := List.mem_singleton.mp exit
      obtain ⟨read, _, align⟩ := b2.low
      exact code.missing (text.now b2.stage.frame) stack (load b2 rfl) even read align
    · intro t pc sp g b1 err
      exact k t pc sp g (b1.spent.wider (fun _ h => h) (by omega)) err
  | cons x rest =>
  rw [List.length_cons] at bound
  have few : rest.length < 1003 := by omega
  have place := Stage.slot_in rest.length few b1.stage
  have lax : Span G.I (G.vm + 312) 1 := by
    have := b1.stage.fixed.2.field 8 1 (by decide)
    rwa [BitVec.add_assoc] at this
  refine .block (code.peek (text.now fr1) sp1 engine1 b1.stage.read lined.1
    ((fr1.read b1.stage.fixed.1).trans b1.stage.header.1) st1.1 few
    ((fr1.read lax).trans b1.stage.header.2.2)
    (b1.stage.rows.read.field (24 * rest.length) 24 (by omega)) (by rw [place]; omega)
    st1.2.2.1.1 (b1.words.get rfl) read align)
    fun ⟨_, r2, m2⟩ ⟨pc2, back2, sp2, g2, ptr2, len2, lax2, five2, mem2⟩ => ?_
  dsimp only at pc2 back2 sp2 g2 ptr2 len2 lax2 five2 mem2
  subst pc2 mem2
  refine makeNumber (limit := 5) (d := 48) (x := x) needs.number needs.box
    ⟨rfl, by dsimp only; rw [back2]; exact code.even.1, g2.trans g1', by
      dsimp only
      rw [sp2]
      exact b1.stage.enter deep (by dsimp only; omega)⟩ le_rfl
    (Stage.peek st1) ptr2 len2 lax2 five2 le_rfl (by dsimp only; omega)
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3⟩ spent3 value => ?_
  dsimp only at pc3 sp3 g3 spent3 value
  rw [back2] at pc3
  subst pc3
  rw [sp2] at spent3 sp3
  have b3 := b1.step (o := 8) (n := 8) (spent3.wider (by simp) le_rfl) rfl (by decide) (by decide)
  rw [Nat.zero_add] at b3
  obtain ⟨i, lock, version, sequence, seen, rfl⟩ := words _ b3.stage.frame.same
  exact check_run code text needs.box even sp3 (g3.trans (g2.trans g1')) b3
    (b1.stage.same st1 spent3 (by dsimp only; omega)) value
    seen room k

/-- A timelock opcode does what its rule on the main stack says. -/
theorem time_run {j : Job} {op : UInt8} {on : Bool} {check : Int → Bool}
    (code : TextAccess j.p base img.size → TimeCode j.p base img bit passes off exits)
    (known : ∀ v m, Given j v m →
      Linked j.p v.I m (base, img) ∧ TimeNeeds (ground j v m) lib ∧
        ∀ now, (∀ x, v.I x → now x = m x) → ∃ i lock version sequence,
          TimeWords j.p now j.pl.vm i lock version sequence ∧ check = passes lock version sequence)
    (flag : Spend.flagWord j.ctx.flags &&& bit = if on then bit else 0) (some : bit ≠ 0)
    (fee : 2 * j.H.charge 24 ≤ j.fee) (deep : 120 ≤ j.need) :
    StackRuns j lib base opcodeArgs op fun _ => timeStack on check := by
  intro v ⟨_, r, m⟩ _ ⟨pc, even, stack, thread, args, given⟩
  obtain ⟨-, -, -, -, engine⟩ := args
  dsimp only at pc even stack thread engine given
  subst pc
  obtain ⟨text, needs, words⟩ := known v m given
  have ready := code text.1
  obtain ⟨items, eq, st, bound⟩ := given.items
  have e := given.stage
  have area := given.area
  have enough := given.enough
  obtain ⟨f, base'⟩ : ∃ f, v.a.sp = f + word 72 :=
    ⟨v.a.sp - word 72, (BitVec.sub_add_cancel _ _).symm⟩
  replace e : Stage (ground j v m) ⟨f + word 72, v.a.depth, 48⟩ m := by
    rw [← base', ← area.2]
    exact e
  obtain ⟨read, write, align⟩ := e.under (by omega) (by omega)
  obtain ⟨guard, limit⟩ := e.guard (by dsimp only; omega)
  have fixed : Span v.I j.pl.vm 4 := by
    have := (given.holds.engine.fixed (j.pl.vm, 128) (by simp [Loop.fixedWords])).field 0 4
      (by simp)
    rwa [BitVec.add_zero] at this
  have flags : DataAccess j.p.readable j.pl.vm 4 := by
    have := e.read.field 0 4 (by decide)
    exact ⟨by have := e.lined.1; change j.pl.vm.toNat % 8 = 0 at this; omega,
      by rwa [BitVec.add_zero] at this⟩
  refine .block (ready.start text.2.2 (stack.trans base') engine flags
    (by rw [thread]; exact guard) (by rw [thread]; exact limit) read write align)
    fun ⟨_, r0, m0⟩ ⟨five0, pc0, sp0, g0, engine0, mem0⟩ => ?_
  dsimp only at five0 pc0 sp0 g0 engine0 mem0
  have cover : covers [(0, 72), (72 + 8, 40)] [(0, 8, r 1), (0, 8, r 1)] = true := rfl
  have b0 : Body (ground j v m) f 48 72 40 [] m 0 [(0, r 1)] m0 := by
    rw [mem0]
    exact Body.enter e (by decide) (by omega) (by omega) (List.forall_mem_nil _) cover rfl
  have st0 : Items (ground j v m) items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 40) e (by decide) (by omega) (by omega) cover st
  have fr0 := b0.stage.frame
  rw [show readLE m0 j.pl.vm 4 = Spend.flagWord j.ctx.flags from
    (fr0.read fixed).trans given.holds.engine.flags] at five0
  simp only [five0, flag] at pc0
  have finish (at_ : Word) (t : State) (pc : t.pc = r 1) (sp : t.regs 2 = f + word 72)
      (g : t.regs 27 = v.g)
      (spent : GoSpent j.H (f + word 72) [(f + word 80, 40)] (2 * j.H.charge 24) m t.mem)
      (answer : Answer (ground j v m) m (timeStack on check (items.map Item.bytes)) (t.regs 10)
        t.mem) : Back ⟨at_, r, m⟩ t ∧ Loop.StackAfter j v m (timeStack on check v.st.stack)
          (t.regs 10) t.mem := by
    refine ⟨⟨pc, sp.trans (base'.symm.trans stack.symm), g.trans thread.symm⟩, ?_⟩
    rw [← eq] at answer
    refine answer.after fee ?_
    rw [base', show f + word 72 + word 8 = f + word 80 by rw [BitVec.add_assoc]; rfl]
    refine ⟨spent.grown, fun x safe off => spent.kept x safe fun r mem => ?_⟩
    rw [List.mem_singleton.mp mem]
    exact off _ (by simp [spots])
  have g0' : r0 27 = v.g := g0.trans thread
  cases on with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl] at pc0
    subst pc0
    obtain ⟨read, _, align⟩ := b0.low
    have home := b0.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at home
    have load : DataAccess (ground j v m).p.readable f 8 := by
      simpa [word] using fr0.load (off := 0) (by dsimp only; omega) rfl
    refine .block (ready.skip (text.now fr0) sp0 (by rw [five0]; exact flagWord_quiet _) home even
      load) fun t ⟨pc, sp, g, err, mem⟩ => .done (finish _ t pc sp (g.trans g0') ?_ ?_)
    · rw [mem]
      exact b0.spent.wider (fun _ h => h) (Nat.zero_le _)
    rw [err, mem]
    exact kept_answer st0
  | true =>
    rw [ite_eq_left rfl, ite_eq_right some] at pc0
    subst pc0
    exact flag_run (G := ground j v m) ready text needs le_rfl even sp0 g0' engine0 b0 st0 bound
      words (by have := given.enough; exact fee.trans this)
      fun t pc sp g spent answer => .done (finish _ t pc sp g spent answer)

/-- The code of the opcode function and of its callees is linked, and the engine
holds the transaction of the spend. -/
def Known (j : Job) (lib : Library) (spend : SpendContext) (base : Word)
    (code : Array (BitVec 8)) : Prop :=
  ∀ v m, Given j v m → Linked j.p v.I m (base, code) ∧ TimeNeeds (ground j v m) lib ∧
    TimeGiven j.p v.I spend j.ctx.checker j.pl.vm m

variable {j : Job} {spend : SpendContext}

/-- OP_CHECKLOCKTIMEVERIFY from entry to return. -/
theorem checkLockTimeVerify_runs
    (known : Known j lib spend btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify)
    (fee : 2 * j.H.charge 24 ≤ j.fee) (deep : 120 ≤ j.need) :
    Runs j lib btcdRV64OpCheckLockTimeVerifyBase opcodeArgs 0xb1 := by
  refine (time_run LockTime.code (fun v m given => ?_) (flagWord_lockTime _) (by decide) fee
    deep).runs lockTime_stack
  obtain ⟨text, needs, time⟩ := known v m given
  refine ⟨text, needs, fun now same => ?_⟩
  obtain ⟨lock, version, sequence, words, check, -⟩ := time.words same
  exact ⟨_, lock, version, sequence, words, check⟩

/-- OP_CHECKSEQUENCEVERIFY from entry to return. -/
theorem checkSequenceVerify_runs
    (known : Known j lib spend btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify)
    (fee : 2 * j.H.charge 24 ≤ j.fee) (deep : 120 ≤ j.need) :
    Runs j lib btcdRV64OpCheckSequenceVerifyBase opcodeArgs 0xb2 := by
  refine (time_run Sequence.code (fun v m given => ?_) (flagWord_sequence _) (by decide) fee
    deep).runs sequence_stack
  obtain ⟨text, needs, time⟩ := known v m given
  refine ⟨text, needs, fun now same => ?_⟩
  obtain ⟨lock, version, sequence, words, -, check⟩ := time.words same
  exact ⟨_, lock, version, sequence, words, check⟩

end BtcLean.Impl.ISA.RV64.Timelock
