import BtcLean.Impl.ISA.LoopCond
import BtcLean.Impl.ISA.RV64.LoopFail

/-!
  # OP_ELSE and OP_ENDIF on RV64

  The dispatcher handles both opcodes itself. OP_ELSE changes the last word of
  the array of open conditionals, and OP_ENDIF makes the slice shorter. Both
  return an error if no conditional is open.

  Checked claim: the dispatcher does what the Script rule says for these two
  opcodes, in branches that run and in branches that do not.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData record rvData word)
open BtcLean.Script (Opcode ScriptError)

set_option maxRecDepth 100000

/-- From offset `off` the block passes the message for an open conditional that
does not exist, with the name of the opcode, to the concatenation. -/
def AsksFour (off next : Nat) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (entry : Word),
    Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m →
    TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size → r 11 = entry →
    DataAccess p.readable (entry + 8) 8 → DataAccess p.readable (entry + 16) 8 →
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64ConcatString4TrampolineBase ∧
        t.regs 1 = btcdRV64DispatchOpcodeBase + word next ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0x5a4dbb ∧ t.regs 12 = 19 ∧
        t.regs 13 = readLE m (entry + 8) 8 ∧ t.regs 14 = readLE m (entry + 16) 8 ∧
        t.regs 15 = 0x5a3cc6 ∧ t.regs 16 = 18 ∧ t.regs 17 = 0x5b968d ∧ t.regs 8 = 37 ∧ t.mem = m

variable {j : Job} {lib : Library} {v : Visit} {m0 m : Memory} {r : Nat → Word} {op : UInt8}
  {off next last back cost : Nat} {l : List (Nat × Word)} {e : ScriptError} {pc : Word}
  {r0 : Nat → Word}

private theorem else_asks : AsksFour 646 688 := by
  intro p r m entry image run at_ name size
  refine region_enter (isa_region btcdRV64DispatchOpcode 646 42).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  simp only [at_]
  subst eq
  exact ⟨name, size, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

private theorem endif_asks : AsksFour 762 804 := by
  intro p r m entry image run at_ name size
  refine region_enter (isa_region btcdRV64DispatchOpcode 762 42).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  simp only [at_]
  subst eq
  exact ⟨name, size, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

private theorem else_fills : Fills 688 710 := by error_fill 688 22

private theorem else_ends : Ends 710 722 := by error_end 710 12

private theorem endif_fills : Fills 804 826 := by error_fill 804 22

private theorem endif_ends : Ends 826 838 := by error_end 826 12

/-- The two result registers change places before the frame closes. -/
def Swaps (off back : Nat) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory),
    Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m →
    TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size →
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + word back ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 5 ∧ t.mem = m

private theorem else_swaps : Swaps 718 722 := by
  intro p r m image run
  refine region_enter (isa_region btcdRV64DispatchOpcode 718 4).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped 4
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩

private theorem endif_swaps : Swaps 834 838 := by
  intro p r m image run
  refine region_enter (isa_region btcdRV64DispatchOpcode 834 4).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped 4
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩

/-- An opcode whose block joins four strings returns an error. -/
theorem fail_four (h : Dispatches j.p v.I m0) (code : ErrorCode (ground j v m0) lib)
    (asks : AsksFour off next) (fills : Fills next last) (ends : Ends last back)
    (resumes : Resumes back)
    (even : btcdRV64DispatchOpcodeBase + word next &&& ~~~1 =
      btcdRV64DispatchOpcodeBase + word next)
    (even' : btcdRV64DispatchOpcodeBase + word last &&& ~~~1 =
      btcdRV64DispatchOpcodeBase + word last)
    (sp : r 2 = v.a.sp - word 104) (g : r 27 = v.g)
    (self : r 11 = record btcdRV64OpcodesBase v.op)
    (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error e)
    (given : Given (j.under 104) v m0)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Served j.p lib (AtLeave j v ⟨pc, r0, m0⟩)
      ⟨btcdRV64DispatchOpcodeBase + word off, r, m0⟩ := by
  have b := open_frame given
  have enough : j.fee ≤ j.H.room m0 := given.enough
  have slot (o : Word) (fits : o.toNat + 8 ≤ 32) (even : o.toNat % 8 = 0) :
      DataAccess j.p.readable (record btcdRV64OpcodesBase v.op + o) 8 :=
    Spend.rvSlot (h.table.read v.op) (record_lined h.table.lined) fits (by decide) even
  obtain ⟨name, _, size⟩ := code.names v.op
  refine .block (asks _ _ _ _ h.code.2.2 h.code.1 self (slot 8 (by decide) (by decide))
    (slot 16 (by decide) (by decide)))
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, buf1, a1, n1, a2, n2, a3, n3, a4, n4, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 buf1 a1 n1 a2 n2 a3 n3 a4 n4 mem1
  subst pc1 mem1
  have total : fourSize r1 ≤ 128 := by
    rw [fourSize, n1, n2, n3, n4]
    change (readLE m1 (record btcdRV64OpcodesBase v.op + 16) 8).toNat ≤ 22 at size
    change 19 + _ + 18 + 37 ≤ 128
    omega
  have pay := fee _ total
  refine b.four code link1 even (sp1.trans sp) buf1
    (by rw [a1, n1]; unfold InData; decide +kernel) (by rw [a2, n2]; exact name)
    (by rw [a3, n3]; unfold InData; decide +kernel)
    (by rw [a4, n4]; unfold InData; decide +kernel) rfl (by decide) (by decide)
    (by change 0 + j.H.charge _ ≤ j.H.room m1; omega)
    fun ⟨_, r2, m2⟩ pc2 sp2 g2 b2 => ?_
  dsimp only at pc2 sp2 g2 b2
  subst pc2
  exact fail_tail h code b2 fills ends resumes even' sp2 (g2.trans (g1.trans g)) rule given
    (by rw [Nat.zero_add]; exact pay)

/-- The number of open conditionals is not zero. -/
theorem some_open (n : Nat) (small : n + 1 < 2 ^ 60) : ¬ (word (n + 1) == 0) = true := by
  rw [beq_iff_eq]
  intro zero
  have := congrArg BitVec.toNat zero
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  exact absurd this (Nat.succ_ne_zero _)

private theorem one_less (n : Word) : n + 1 + -1 = n := by
  rw [BitVec.add_assoc]
  exact BitVec.add_zero n

private theorem times_eight (n conds : Word) : n <<< 3 + conds = conds + 8 * n := by
  bv_decide

/-- The slot of the innermost conditional, as the code computes it. -/
theorem last_slot (conds : Word) (outer : List Bool) :
    (word (outer.length + 1) + -1) <<< 3 + conds = lastCond conds outer := by
  rw [lastCond, word, word, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 outer.length = n
  change (n + 1 + -1) <<< 3 + conds = conds + 8 * n
  rw [one_less, times_eight]

/-- The dispatcher switches the innermost conditional for OP_ELSE. -/
theorem dispatch_else (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ v m, j.extra v.I m → ErrorCode (ground j v m) lib)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 103 := by
  refine dispatch_inline known (off := 592) (by decide +kernel) ?_
  rintro v ⟨_, r, m⟩ op ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  have h := known _ _ given.extra
  obtain ⟨self, rec, _⟩ := regs.same (by rw [op]; decide) (by rw [op]; decide)
  have kind : Opcode.ofByte v.op = .opElse := by rw [op]; decide
  have low : Given j (v.lower 104) m := given.lower (fun _ _ => rfl) rfl
  have engine : Engine j.p v.I j.ctx j.pl m := given.holds.engine
  have read (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess j.p.readable (j.pl.vm + o) 8 :=
    Spend.rvSlot engine.read engine.lined.1 fits (by decide) even
  rcases shape : v.st.conditions with _ | ⟨c, outer⟩
  · have count : readLE m (j.pl.vm + 360) 8 = 0 := by
      have := given.holds.record.2.1
      rwa [shape] at this
    have run : CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word 592, r, m⟩ fun t =>
        t.pc = btcdRV64DispatchOpcodeBase + word 646 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
          t.regs 11 = r 11 ∧ t.mem = m := by
      refine region_enter (isa_region btcdRV64DispatchOpcode 592 130).property h.code.2.2
        h.code.1 (by decide) rfl fun site eq mapped ex => ?_
      rv_block mapped
      rw [self, count]
      refine ⟨read _ (by decide) (by decide), ?_⟩
      rw [ite_eq_left (by decide)]
      subst eq
      exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
    refine .block run fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, rec1, mem1⟩ => ?_
    dsimp only at pc1 sp1 g1 rec1 mem1
    subst pc1 mem1
    exact fail_four h (code _ _ given.extra) else_asks else_fills else_ends (by decide +kernel)
      (by decide) (by decide) (sp1.trans sp) (g1.trans g) (rec1.trans rec)
      (unbalanced_rule (.inl kind) shape) given fee
  · obtain ⟨base, count, few, small, word_⟩ := low.last shape
    change readLE m (j.pl.vm + 352) 8 = v.conds at base
    change readLE m (j.pl.vm + 360) 8 = word (outer.length + 1) at count
    change outer.length + 1 ≤ v.room at few
    change v.room < 2 ^ 60 at small
    change readLE m (lastCond v.conds outer) 8 = condWord c outer at word_
    have own : GoOwned j.p j.H v.a v.I v.conds (8 * v.room) m :=
      given.holds.owned (v.conds, 8 * v.room) (by simp [cells])
    have lined : v.conds.toNat % 8 = 0 := given.holds.conditions.1
    have access : DataAccess j.p.readable (lastCond v.conds outer) 8 ∧
        DataAccess j.p.writable (lastCond v.conds outer) 8 := by
      have wrap := own.read.1
      have at_ : (lastCond v.conds outer).toNat = v.conds.toNat + 8 * outer.length := by
        rw [lastCond, word, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have part {allowed : Word → Prop} (span : Span allowed v.conds (8 * v.room)) :
          Span allowed (lastCond v.conds outer) 8 := by
        refine ⟨by omega, fun i lt => ?_⟩
        have := span.2 (8 * outer.length + i) (by omega)
        rwa [lastCond, word, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ⟨⟨by omega, part own.read⟩, ⟨by omega, part own.write⟩⟩
    have run : CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word 592, r, m⟩ fun t =>
        t.pc = btcdRV64DispatchOpcodeBase + word 718 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
          t.regs 5 = 0 ∧ t.regs 10 = 0 ∧
          t.mem = if outer.all id then
            storeLE 8 m (lastCond v.conds outer) (condWord (!c) outer) else m := by
      refine region_enter (isa_region btcdRV64DispatchOpcode 592 130).property h.code.2.2
        h.code.1 (by decide) rfl fun site eq mapped ex => ?_
      rv_block mapped
      rw [self, count]
      refine ⟨read _ (by decide) (by decide), ?_⟩
      rw [ite_eq_right (some_open _ (by omega))]
      rv_block mapped
      rw [self, base, last_slot, word_]
      refine ⟨read _ (by decide) (by decide), access.1, ?_⟩
      rcases open_ : outer.all id with _ | _
      · have two : condWord c outer = 2 := by rw [condWord, open_]; rfl
        rw [two, ite_eq_left (by decide)]
        rv_block mapped
        rv_block mapped
        subst eq
        exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases c with
        | false =>
          have off : condWord false outer = 0 := by rw [condWord, open_]; rfl
          have on : condWord (!false) outer = 1 := by rw [condWord, open_]; rfl
          rw [off, on, ite_eq_right (by decide)]
          rv_block mapped
          refine putCode mapped ex access.2 fun next => ?_
          clear mapped
          rename' next => mapped
          rv_block mapped
          rv_block mapped
          subst eq
          exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | true =>
          have on : condWord true outer = 1 := by rw [condWord, open_]; rfl
          have off : condWord (!true) outer = 0 := by rw [condWord, open_]; rfl
          rw [off, on, ite_eq_left (by decide)]
          rv_block mapped
          rv_block mapped
          refine putCode mapped ex access.2 fun next => ?_
          clear mapped
          rename' next => mapped
          rv_block mapped
          subst eq
          exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine .block run fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, tab, nil, mem1⟩ => ?_
    dsimp only at pc1 sp1 g1 tab nil mem1
    subst pc1
    have done : After j (v.lower 104) m (opcodeRule j.ctx v.op v.data.bytes v.next v.st) 0 m1 := by
      rw [else_rule kind shape, mem1]
      rcases open_ : outer.all id with _ | _
      · exact low.unflipped shape open_
      · exact low.flip shape
    have code1 := (known _ _ (j.steady _ _ _ m1 given.extra fun x own => ⟨own,
      ((low.holds.inputs (J := v.I) low.frame low.area.2.ge done.spent) x own).2⟩)).code
    refine .block (else_swaps _ _ _ code1.2.2 code1.1) fun t ⟨pc2, sp2, g2, val, mem2⟩ => .done ?_
    refine .lower (by decide +kernel) pc2 (sp2.trans (sp1.trans sp)) (g2.trans (g1.trans g))
      mem2 given ?_
    rw [val, tab]
    exact done

/-- The dispatcher closes the innermost conditional for OP_ENDIF. -/
theorem dispatch_endif (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ v m, j.extra v.I m → ErrorCode (ground j v m) lib)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 104 := by
  refine dispatch_inline known (off := 740) (by decide +kernel) ?_
  rintro v ⟨_, r, m⟩ op ⟨pc, sp, g, regs, given⟩
  dsimp only at pc sp g regs given
  subst pc
  have h := known _ _ given.extra
  obtain ⟨self, rec, _⟩ := regs.same (by rw [op]; decide) (by rw [op]; decide)
  have kind : Opcode.ofByte v.op = .endIf := by rw [op]; decide
  have low : Given j (v.lower 104) m := given.lower (fun _ _ => rfl) rfl
  have engine : Engine j.p v.I j.ctx j.pl m := given.holds.engine
  have read : DataAccess j.p.readable (j.pl.vm + 360) 8 :=
    Spend.rvSlot engine.read engine.lined.1 (by decide) (by decide) (by decide)
  have write : DataAccess j.p.writable (j.pl.vm + 360) 8 :=
    Spend.rvSlot engine.write engine.lined.1 (by decide) (by decide) (by decide)
  rcases shape : v.st.conditions with _ | ⟨c, outer⟩
  · have count : readLE m (j.pl.vm + 360) 8 = 0 := by
      have := given.holds.record.2.1
      rwa [shape] at this
    have run : CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word 740, r, m⟩ fun t =>
        t.pc = btcdRV64DispatchOpcodeBase + word 762 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
          t.regs 11 = r 11 ∧ t.mem = m := by
      refine region_enter (isa_region btcdRV64DispatchOpcode 740 98).property h.code.2.2
        h.code.1 (by decide) rfl fun site eq mapped ex => ?_
      rv_block mapped
      rw [self, count]
      refine ⟨read, ?_⟩
      rw [ite_eq_left (by decide)]
      subst eq
      exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
    refine .block run fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, rec1, mem1⟩ => ?_
    dsimp only at pc1 sp1 g1 rec1 mem1
    subst pc1 mem1
    exact fail_four h (code _ _ given.extra) endif_asks endif_fills endif_ends (by decide +kernel)
      (by decide) (by decide) (sp1.trans sp) (g1.trans g) (rec1.trans rec)
      (unbalanced_rule (.inr kind) shape) given fee
  · obtain ⟨_, count, few, small, _⟩ := low.last shape
    change readLE m (j.pl.vm + 360) 8 = word (outer.length + 1) at count
    change outer.length + 1 ≤ v.room at few
    change v.room < 2 ^ 60 at small
    have less : word (outer.length + 1) + -1 = word outer.length := by
      rw [word, word, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 outer.length = n
      exact one_less n
    have run : CheckedArrives j.p ⟨btcdRV64DispatchOpcodeBase + word 740, r, m⟩ fun t =>
        t.pc = btcdRV64DispatchOpcodeBase + word 834 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
          t.regs 5 = 0 ∧ t.regs 10 = 0 ∧
          t.mem = storeLE 8 m (j.pl.vm + 360) (word outer.length) := by
      refine region_enter (isa_region btcdRV64DispatchOpcode 740 98).property h.code.2.2
        h.code.1 (by decide) rfl fun site eq mapped ex => ?_
      rv_block mapped
      rw [self, count]
      refine ⟨read, ?_⟩
      rw [ite_eq_right (some_open _ (by omega))]
      rv_block mapped
      rw [self, less]
      refine putCode mapped ex write fun next => ?_
      clear mapped
      rename' next => mapped
      rv_block mapped
      subst eq
      exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine .block run fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, tab, nil, mem1⟩ => ?_
    dsimp only at pc1 sp1 g1 tab nil mem1
    subst pc1
    have done : After j (v.lower 104) m (opcodeRule j.ctx v.op v.data.bytes v.next v.st) 0 m1 := by
      rw [endif_rule kind shape, mem1]
      exact low.close shape
    have code1 := (known _ _ (j.steady _ _ _ m1 given.extra fun x own => ⟨own,
      ((low.holds.inputs (J := v.I) low.frame low.area.2.ge done.spent) x own).2⟩)).code
    refine .block (endif_swaps _ _ _ code1.2.2 code1.1) fun t ⟨pc2, sp2, g2, val, mem2⟩ =>
      .done ?_
    refine .lower (by decide +kernel) pc2 (sp2.trans (sp1.trans sp)) (g2.trans (g1.trans g))
      mem2 given ?_
    rw [val, tab]
    exact done

end BtcLean.Impl.ISA.RV64.Loop
