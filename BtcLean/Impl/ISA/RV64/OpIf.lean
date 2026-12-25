import BtcLean.Impl.ISA.RV64.OpIfStore

/-!
  # btcd's OP_IF and OP_NOTIF on RV64

  Both functions open a conditional. In a branch that runs they take the value
  from the main stack. In a tapscript the value must be empty or the byte 1. In
  a branch that does not run they leave the stack alone, and the new branch does
  not run either.

  Checked claims:
  * The fields of the engine tell popIfBool the rule for the current script.
  * For every state of the loop, opcodeIf and opcodeNotIf do what the Script
    rule says for OP_IF and OP_NOTIF.
-/

namespace BtcLean.Impl.ISA.RV64.OpIf

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (Body Ground Items Stage ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Loop (Runs opcodeArgs)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode SigVersion castToBool)

set_option maxRecDepth 32768

variable {j : Job} {lib : Library} {v : Visit} {m heap : Memory} {op : UInt8}
  {base : Word} {code : Array (BitVec 8)} {neg : Bool}

/-- The word of the innermost conditional is 1 if and only if the branch runs. -/
theorem condWord_one {c : Bool} {outer : List Bool} :
    condWord c outer = 1 ↔ (c :: outer).all id = true := by
  unfold condWord
  cases c <;> cases h : outer.all id <;> simp [h]

/-- The flags have no bit for the policy rule on minimal arguments. -/
theorem flags_lax (flags : Script.Flags) : Spend.flagWord flags &&& 16384 = 0 := by
  cases flags
  decide +revert +kernel

private theorem if_bytes : ∀ (i : Fin 256) (neg : Bool),
    Opcode.ofByte (UInt8.ofNat i) = .opIf neg → i.val = 99 ∨ i.val = 100 := by decide +kernel

/-- Both opcodes need the rules of the current script. -/
theorem not_bare (kind : Opcode.ofByte op = .opIf neg) : ¬Bare op := by
  have at_ := if_bytes ⟨op.toNat, op.toNat_lt⟩ neg (by rwa [UInt8.ofNat_toNat])
  dsimp only at at_
  rintro (low | eq | eq)
  · omega
  · rw [eq] at at_
    revert at_
    decide
  · rw [eq] at at_
    revert at_
    decide

/-- The engine asks for a minimal argument exactly in a tapscript. -/
theorem marks (h : Given j v m) (kind : Opcode.ofByte v.op = .opIf neg)
    (calm : Calm j.p j.H v.a v.I v.I j.pl.vm m heap) :
    Marks j.pl.vm heap (decide (j.ctx.sigVersion = .tapscript)) := by
  have wit : (j.pl.vm + word 384, 48) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  have one : readLE heap (j.pl.vm + 384) 8 = readLE m (j.pl.vm + 384) 8 :=
    calm.field wit (add := 0) (by decide)
  have two : readLE heap (j.pl.vm + 392) 8 = readLE m (j.pl.vm + 392) 8 :=
    calm.field wit (add := 8) (by decide)
  have mode := h.mode.kept one two
  have bare := not_bare kind
  have flags : readLE heap j.pl.vm 4 &&& 16384 = 0 := by
    have seen : Span (fun x => heap x = m x) j.pl.vm 4 := by
      have := (h.holds.engine.fixed (j.pl.vm, 128) (by simp [fixedWords])).field 0 4
        (by change 0 + 4 ≤ 128; decide)
      rw [show j.pl.vm + BitVec.ofNat 64 0 = j.pl.vm from BitVec.add_zero _] at this
      exact this.mono fun x mem => (calm.1 x mem).2
    rw [Taproot.read_kept (fun _ same => same) seen, h.holds.engine.flags]
    exact flags_lax _
  revert mode
  cases j.ctx.sigVersion with
  | base => exact fun mode => ⟨flags, .inl (mode.2.resolve_right bare)⟩
  | witnessV0 => exact fun mode => ⟨flags, .inr mode.2.2⟩
  | tapscript => exact fun mode => mode.2

/-- The removal of an item leaves the inputs and the words of the loop alone. -/
theorem quiet {cost : Nat} (h : Given j v m)
    (spent : GoSpent j.H v.a.sp [slots v.a.sp, (j.pl.vm + 296, 8)] cost m heap) :
    Calm j.p j.H v.a v.I v.I j.pl.vm m heap := by
  have wide : GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion)
      cost m heap := spent.wider (fun r one => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl <;> simp [cells, openWords]) le_rfl
  have top := h.area.2.ge
  exact ⟨fun x mem => ⟨mem, (h.holds.inputs (J := v.I) h.frame top wide x mem).2⟩, fun r mem =>
    ⟨(h.holds.still r mem).after spent.grown, h.holds.quiet h.frame top wide r mem⟩⟩

/-- The two functions do what the Script rule says for OP_IF and OP_NOTIF. -/
theorem opens_runs (blocks : Code base code neg) (kind : Opcode.ofByte op = .opIf neg)
    (known : ∀ v m, j.extra v.I m → Known (ground j v m) lib base code)
    (even : base + BitVec.ofNat 64 82 &&& ~~~1 = base + BitVec.ofNat 64 82 ∧
      base + BitVec.ofNat 64 148 &&& ~~~1 = base + BitVec.ofNat 64 148) (deep : 296 ≤ j.need)
    (fee : ∀ k ≤ 2 * j.ctx.script.length + 1024,
      j.H.charge 24 + j.H.charge (8 * k) ≤ j.fee) :
    Runs j lib base opcodeArgs op := by
  rintro v ⟨at_, r, m⟩ rfl ⟨pc, ret, sp, g, ⟨_, _, _, _, self⟩, h⟩
  dsimp only at pc ret sp g self h ⊢
  subst pc
  have k := known _ _ h.extra
  have deep' : 88 + 208 ≤ v.a.depth := le_trans deep h.area.1
  have top := h.area.2
  have back : v.a.sp - word 88 + 88 = v.a.sp := BitVec.sub_add_cancel _ _
  obtain ⟨items, eq, stack⟩ := h.holds.stack
  have b := h.body (rs := [(j.pl.vm + 296, 8)]) (args := 40) (size := 88) (d := 208) deep' rfl
    (by simp [Handler.home, ground])
  obtain ⟨guard, bound⟩ := h.stage.guard (by omega)
  have run := blocks.opens (v.a.sp - word 88) j.p r m (k.self.now b.stage.frame) k.self.1
    ⟨sp.trans back.symm, by rw [g]; exact guard, by rw [g, back]; exact bound,
      b.low.2.1, b.low.2.2⟩
  rw [show at_ + BitVec.ofNat 64 0 = at_ from BitVec.add_zero _] at run
  refine .block run fun ⟨_, r0, m0⟩ ⟨pc0, sp0, g0, self0, mem0⟩ => ?_
  dsimp only at pc0 sp0 g0 self0 mem0
  rw [self] at self0 mem0
  subst pc0
  have b0 := b.puts (st := [(0, 8, r 1), (0, 8, r 1), (128, 8, j.pl.vm)])
    (q := [(128, j.pl.vm), (0, r 1)]) (by decide) rfl rfl
  have stack0 : Items (ground j v m) items m0 := by
    rw [mem0]
    exact b.puts_items (by decide) rfl stack
  rw [← mem0] at b0
  have at0 := h.popped (b0.changed (Nat.zero_le _)) le_rfl ⟨items, eq, stack0⟩
  have fr0 := b0.stage.frame
  have engine := h.holds.engine
  have done {c : Bool} {rest : List (List UInt8)} (t : State)
      (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st =
        .ok { v.st with stack := rest, conditions := c :: v.st.conditions })
      (ended : t.pc = r 1 ∧ t.regs 2 = v.a.sp ∧ t.regs 27 = v.g ∧
        After j v m (.ok { v.st with stack := rest, conditions := c :: v.st.conditions })
          (t.regs 10) t.mem) :
      Back ⟨at_, r, m⟩ t ∧ After j v m (opcodeRule j.ctx v.op v.data.bytes v.next v.st)
        (t.regs 10) t.mem :=
    ⟨⟨ended.1, ended.2.1.trans sp.symm, ended.2.2.1.trans g.symm⟩, by
      rw [rule]
      exact ended.2.2.2⟩
  obtain ⟨line, fits, small, words⟩ := at0.conditions
  obtain ⟨base_, len, _⟩ := at0.record
  dsimp only at base_ len fits words
  have own7 : GoOwned j.p j.H v.a v.I v.conds (8 * v.room) m0 :=
    at0.owned (v.conds, 8 * v.room) (by simp [cells])
  have low : v.st.conditions.length < 2 ^ 31 := by
    have := h.nested
    have := h.position.2
    have := h.next.2
    have := engine.size.2.2
    omega
  cases runs : v.st.conditions.all id with
  | false =>
    obtain ⟨c, outer, shape⟩ : ∃ c outer, v.st.conditions = c :: outer := by
      cases shape : v.st.conditions with
      | nil => rw [shape] at runs; cases runs
      | cons c outer => exact ⟨c, outer, rfl⟩
    have other : condWord c outer ≠ 1 := fun one => by
      rw [shape, condWord_one.mp one] at runs
      cases runs
    rw [shape] at len fits words low
    refine .block (blocks.skips j.pl.vm v.conds _ outer _ _ _ (k.self.now fr0) k.self.1
      ⟨self0, engine.read, engine.lined.1, by simp only [List.length_cons] at low; omega, len,
        base_, last_access own7.read line fits, words.1, other⟩)
      fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, self1, new1, mem1⟩ => ?_
    dsimp only at pc1 sp1 g1 self1 new1 mem1
    subst pc1 mem1
    refine (ends (c := false) (rest := v.st.stack) h k blocks deep' b0 stack0 eq (sp1.trans sp0)
      (g1.trans (g0.trans g)) self1 (new1.trans ?_) ret even.2 fun n le => ?_).mono
        fun t at_ => done t (if_skipped kind runs) at_
    · unfold condWord
      rw [runs]
      rfl
    · have := fee n le
      omega
  | true =>
    have which : ∃ outer : List Bool, outer.length < 2 ^ 59 ∧
        (readLE m0 (j.pl.vm + 360) 8 = 0 ∨
          readLE m0 (j.pl.vm + 360) 8 = word (outer.length + 1) ∧
            readLE m0 (j.pl.vm + 352) 8 = v.conds ∧
            DataAccess j.p.readable (lastCond v.conds outer) 8 ∧
            readLE m0 (lastCond v.conds outer) 8 = 1) := by
      cases shape : v.st.conditions with
      | nil =>
        rw [shape] at len
        exact ⟨[], by decide, .inl len⟩
      | cons c outer =>
        rw [shape] at len fits words low runs
        simp only [List.length_cons] at low
        exact ⟨outer, by omega, .inr ⟨len, base_, last_access own7.read line fits,
          words.1.trans (condWord_one.mpr runs)⟩⟩
    obtain ⟨outer, short, which⟩ := which
    refine .block (blocks.asks j.pl.vm v.conds outer _ _ _ (k.self.now fr0) k.self.1
      ⟨self0, engine.read, engine.lined.1, short, which⟩)
      fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, self1, mem1⟩ => ?_
    dsimp only at pc1 link1 sp1 g1 self1 mem1
    subst pc1 mem1
    have calls : Calls (ground j v m) 208 btcdRV64PopIfBoolBase ⟨btcdRV64PopIfBoolBase, r1, m1⟩ :=
      ⟨rfl, by dsimp only; rw [link1]; exact even.1, g1.trans (g0.trans g), by
        dsimp only; rw [sp1, sp0]; exact b0.stage.enter le_rfl (by dsimp only; omega)⟩
    have cost := fee 0 (by omega)
    have few : items.length ≤ 1000 := by
      have := h.small
      rw [eq, List.length_map] at this
      omega
    refine popIfBool (strict := decide (j.ctx.sigVersion = .tapscript)) k.pop calls le_rfl stack0
      few self1 (fun heap spent => ?_) ?_ fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent chosen => ?_
    · dsimp only at spent
      rw [sp1, sp0] at spent
      have b' := b0.step (o := 0) (n := 0) (spent.wider (by simp) le_rfl) rfl (by decide)
        (by decide)
      exact marks h kind (quiet h (b'.changed (Nat.zero_le _)))
    · have one : j.H.room m ≤ j.H.room m1 + 0 := b0.spent.grown.room
      have two := h.enough
      change j.H.charge 24 ≤ j.H.room m1
      omega
    dsimp only at pc2 sp2 g2 spent chosen
    rw [link1] at pc2
    subst pc2
    rw [sp1, sp0] at spent
    have b2 := b0.step (o := 8) (n := 16) (spent.wider (fun r one => .tail _ one) le_rfl) rfl
      (by decide) (by decide)
    rw [Nat.zero_add] at b2
    change Body (ground j v m) (v.a.sp - word 88) 208 88 40 [(j.pl.vm + 296, 8)] m
      (j.H.charge 24) _ m2 at b2
    have fr2 := b2.stage.frame
    have sp3 := sp2.trans (sp1.trans sp0)
    have g3 := g2.trans (g1.trans (g0.trans g))
    have refuse {e : Script.ScriptError} (bad : r2 11 ≠ 0)
        (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error e) :
        Served j.p lib (fun t => Back ⟨at_, r, m⟩ t ∧
          After j v m (opcodeRule j.ctx v.op v.data.bytes v.next v.st) (t.regs 10) t.mem)
          ⟨at_ + BitVec.ofNat 64 82, r2, m2⟩ := by
      have load := fr2.load (off := 0) (by dsimp only; omega) rfl
      have saved := b2.words.get (off := 0) rfl
      rw [show v.a.sp - word 88 + word 0 = v.a.sp - word 88 from BitVec.add_zero _] at load saved
      refine .block (blocks.refuses _ (r 1) _ _ _ (k.self.now fr2) k.self.1
        ⟨sp3, bad, load, saved⟩) fun t ⟨pc, sp4, g4, err, mem⟩ =>
          .done ⟨⟨pc.trans ret, sp4.trans (back.trans sp.symm), (g4.trans g3).trans g.symm⟩, ?_⟩
      rw [rule, err, mem]
      exact b2.failed (le_trans (Nat.le_add_right _ _) cost) bad
    cases items with
    | nil => exact refuse chosen (if_empty kind runs eq)
    | cons x rest =>
      rcases chosen with ⟨wide, bad⟩ | ⟨fine, value, nil, stack2⟩
      · exact refuse bad (if_wide kind runs eq ⟨of_decide_eq_true wide.1, wide.2⟩)
      refine .block (blocks.takes (v.a.sp - word 88) j.pl.vm (castToBool x.bytes) _ _ _
        (k.self.now fr2) k.self.1 ⟨sp3, nil, value, b2.low.1, b2.low.2.2,
          b2.words.get (off := 128) rfl⟩) fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, self4, new4, mem4⟩ => ?_
      dsimp only at pc4 sp4 g4 self4 new4 mem4
      subst pc4 mem4
      refine (ends (c := if neg then !castToBool x.bytes else castToBool x.bytes)
        (rest := rest.map Item.bytes) h k blocks deep' b2 stack2 rfl sp4 (g4.trans g3) self4
          (new4.trans ?_) ret even.2 fee).mono fun t at_ => done t (if_taken kind runs eq
            fun no => fine ⟨decide_eq_true no.1, no.2⟩) at_
      unfold condWord
      rw [runs]
      rfl

/-- opcodeIf does what the Script rule says for OP_IF. -/
theorem opcodeIf_runs
    (known : ∀ v m, j.extra v.I m → Known (ground j v m) lib btcdRV64OpIfBase btcdRV64OpIf)
    (deep : 296 ≤ j.need) (fee : ∀ k ≤ 2 * j.ctx.script.length + 1024,
      j.H.charge 24 + j.H.charge (8 * k) ≤ j.fee) :
    Runs j lib btcdRV64OpIfBase opcodeArgs 99 :=
  opens_runs opIf_code (by decide) known (by decide) deep fee

/-- opcodeNotIf does what the Script rule says for OP_NOTIF. -/
theorem opcodeNotIf_runs (known : ∀ v m, j.extra v.I m →
      Known (ground j v m) lib btcdRV64OpNotIfBase btcdRV64OpNotIf)
    (deep : 296 ≤ j.need) (fee : ∀ k ≤ 2 * j.ctx.script.length + 1024,
      j.H.charge 24 + j.H.charge (8 * k) ≤ j.fee) :
    Runs j lib btcdRV64OpNotIfBase opcodeArgs 100 :=
  opens_runs opNotIf_code (by decide) known (by decide) deep fee

end BtcLean.Impl.ISA.RV64.OpIf
