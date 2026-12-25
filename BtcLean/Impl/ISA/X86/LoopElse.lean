import BtcLean.Impl.ISA.LoopCond
import BtcLean.Impl.ISA.X86.LoopExecuteBlocks
import BtcLean.Impl.ISA.X86.LoopFail
import BtcLean.Impl.ISA.X86.LoopJoin
import BtcLean.Impl.ISA.X86.LoopNop

/-!
  # OP_ELSE and OP_ENDIF on x86-64

  The dispatcher handles both opcodes itself. OP_ELSE changes the last word of
  the array of open conditionals, and OP_ENDIF makes the slice shorter. Both
  return an error if no conditional is open.

  Checked claim: the dispatcher does what the Script rule says for these two
  opcodes, in branches that run and in branches that do not.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData amdData record word)
open BtcLean.Script (Opcode ScriptError)

set_option maxRecDepth 65536

/-- From offset `off` the block joins the message for a conditional that is not
open with the name of the opcode in RBX. The call returns to offset `next`. -/
def AsksFour (off next : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link op : Word} {depth cost : Nat} {I : Word → Prop}
    {start first : Memory} {s : State},
    Linked p I start (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode) → Canonical p →
    8 ≤ depth → Kept p H dispatchLayout sp g depth I start first [(104, 8, link)] cost s.mem →
    Runs (btcdAMD64DispatchOpcodeBase + word off) sp g s → s.regs 3 = op →
    Span p.readable (op + 8) 8 → Span p.readable (op + 16) 8 →
    CheckedArrives p s fun u =>
      Enters btcdAMD64ConcatString4Base (btcdAMD64DispatchOpcodeBase + word next) sp g s.mem u ∧
      u.regs 0 = 0 ∧ u.regs 3 = 0xabab13 ∧ u.regs 1 = 19 ∧
      u.regs 7 = readLE s.mem (op + 8) 8 ∧ u.regs 6 = readLE s.mem (op + 16) 8 ∧
      u.regs 8 = 0xab9a1e ∧ u.regs 9 = 18 ∧ u.regs 10 = 0xacf31f ∧ u.regs 11 = 37

/-- Decode a block that joins four strings. -/
macro (name := dispatchAskFour) "dispatch_ask_four" : tactic => `(tactic| (
  intro p H sp g link op depth cost I start first s linked user deep h run at_ name size
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd, at_]
  exact ⟨user.read name, user.read size, h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

private theorem else_asks : AsksFour 616 669 := by dispatch_ask_four

private theorem endif_asks : AsksFour 758 811 := by dispatch_ask_four

private theorem else_fills : Fills btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode
    dispatchLayout 669 709 72 := by dispatch_fill

private theorem endif_fills : Fills btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode
    dispatchLayout 811 847 72 := by dispatch_fill

private theorem else_ends : Ends 709 722 := by dispatch_end 722

private theorem endif_ends : Ends 847 860 := by dispatch_end 860

variable {j : Job} {lib : Library} {v : Visit} {s t : State} {e : ScriptError}
  {off mid next last back n d : Nat} {c : Bool} {outer : List Bool}

/-- A block that joins four strings returns an error. -/
theorem fail_four (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 8 + d ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) (h : AtBlock j v off s)
    (asks : AsksFour mid next)
    (fills : Fills btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode dispatchLayout next last 72)
    (ends : Ends last back) (resumes : Resumes back n)
    (canonical : (btcdAMD64DispatchOpcodeBase + word next).toNat < 2 ^ 47)
    (canonical' : (btcdAMD64DispatchOpcodeBase + word last).toNat < 2 ^ 47)
    (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error e)
    (run : Runs (btcdAMD64DispatchOpcodeBase + word mid) (v.a.sp - word 104) v.g t)
    (at_ : t.regs 3 = record btcdAMD64OpcodesBase v.op) (same : t.mem = s.mem) :
    Served j.p lib (AtLeave j v s) t := by
  have big : j.need + 104 ≤ v.a.depth := h.given.area.1
  have room : j.fee ≤ j.H.room s.mem := h.given.enough
  have code' := known _ _ h.given.extra
  have e := code _ _ h.given.extra
  have k : Kept j.p j.H dispatchLayout (v.a.sp - word 104) v.g (v.a.depth - 104) v.I s.mem s.mem
      [(104, 8, readLE s.mem v.a.sp 8)] 0 t.mem := by
    rw [same]
    exact h.kept
  have read (o : Word) (fits : o.toNat + 8 ≤ 32) :
      Span j.p.readable (record btcdAMD64OpcodesBase v.op + o) 8 := by
    simpa using (code'.table.read v.op).field o.toNat 8 fits
  obtain ⟨name, _, size⟩ := e.names v.op
  refine .block (asks code'.code h.user (by omega) k run at_ (read 8 (by decide))
    (read 16 (by decide))) fun u ⟨enters, zero, at1, len1, at2, len2, at3, len3, at4, len4⟩ => ?_
  rw [same] at at2 len2
  have total : fourSize u.regs ≤ 128 := by
    rw [fourSize, len1, len2, len3, len4]
    change 19 + _ + 18 + 37 ≤ 128
    omega
  have pay := fee _ total
  refine join_call e.joinsFour k enters e.joinFour (by omega) canonical zero
    (by rw [at1, len1]; exact InData.span (by unfold InData; decide +kernel) e.data)
    (by rw [at2, len2]; exact name.span e.data)
    (by rw [at3, len3]; exact InData.span (by unfold InData; decide +kernel) e.data)
    (by rw [at4, len4]; exact InData.span (by unfold InData; decide +kernel) e.data) rfl
    (by omega) (by
      simp only [Avoid, Layout.top, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      omega) (by decide) fun w run k => ?_
  exact fail_fill e code'.code h.user fills canonical' (by omega) (by decide) k run (by omega)
    fun x run k => h.fail known ends resumes rule run k (by omega)

/-- The number of open conditionals is not zero. -/
theorem some_open (n : Nat) (small : n + 1 < 2 ^ 60) : ¬(word (n + 1) == 0#64) = true := by
  rw [beq_iff_eq]
  intro zero
  have := congrArg BitVec.toNat zero
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  exact absurd this (Nat.succ_ne_zero _)

/-- The block of OP_ELSE with an open conditional. -/
private theorem else_run (h : AtBlock j v 555 s) (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (shape : v.st.conditions = c :: outer) {q : Word} (eq : v.a.sp - word 104 = q) :
    CheckedArrives j.p s (NilAt 722 q v.g (if outer.all id then
      storeLE 8 s.mem (lastCond v.conds outer) (condWord (!c) outer) else s.mem)) := by
  have engine := h.given.holds.engine
  have vm : s.regs 0 = j.pl.vm := h.args.1
  have text := (known _ _ h.given.extra).code.2.2
  have ex := (known _ _ h.given.extra).code.1
  dsimp only at text ex
  have read (o : Nat) (fits : o + 8 ≤ 440) :
      UserSpan j.p.readable (j.pl.vm + BitVec.ofNat 64 o) 8 :=
    h.user.read (engine.read.field o 8 fits)
  obtain ⟨base, count, few, small, word_⟩ := h.given.last shape
  change readLE s.mem (j.pl.vm + 352#64) 8 = v.conds at base
  change readLE s.mem (j.pl.vm + 360#64) 8 = word (outer.length + 1) at count
  have own := h.given.holds.owned (v.conds, 8 * v.room) (by simp [cells])
  have reads : UserSpan j.p.readable (lastCond v.conds outer) 8 :=
    h.user.read (own.read.field (8 * outer.length) 8 (by omega))
  have writes : UserSpan j.p.writable (lastCond v.conds outer) 8 :=
    h.user.write (own.write.field (8 * outer.length) 8 (by omega))
  have last (r : Nat → Word) (f : Flags) (m : Memory)
      (text : BtcLean.Impl.Btcd.RiscV.Text.Mapped btcdAMD64DispatchOpcodeBase
        btcdAMD64DispatchOpcode m)
      (r4 : r 4 = s.regs 4) (r14 : r 14 = s.regs 14) (r46 : r 46 = s.regs 46)
      (r47 : r 47 = s.regs 47) :
      CheckedArrives j.p ⟨btcdAMD64DispatchOpcodeBase + 610#64, r, f, m, s.fsBase⟩
        (NilAt 722 q v.g m) := by
    x86_block text 719
    x86_block text 722
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, r4.trans (h.run.stack.trans eq),
      r14.trans h.run.thread, r46.trans h.run.low, r47.trans h.run.high⟩, rfl, rfl⟩
  refine from_pc h.run.pc ?_
  x86_block text 616
  x86_norm [vm, count]
  refine ⟨read 360 (by decide), ?_⟩
  rw [ite_eq_right (some_open _ (by omega))]
  x86_block text 595
  x86_norm [vm, base, last_slot]
  change readLE s.mem (v.conds + word (8 * outer.length)) 8 = condWord c outer at word_
  rw [word_]
  refine ⟨read 352 (by decide), reads, ?_⟩
  rcases open_ : outer.all id with _ | _
  · have two : condWord c outer = 2 := by rw [condWord, open_]; rfl
    rw [two, ite_eq_left (by decide)]
    x86_block text 610
    exact last _ _ _ text rfl rfl rfl rfl
  cases c with
  | false =>
    have off : condWord false outer = 0 := by rw [condWord, open_]; rfl
    have on : condWord (!false) outer = 1 := by rw [condWord, open_]; rfl
    rw [off, on, ite_eq_right (by decide)]
    x86_block text
    x86_norm [last_slot]
    refine store_next text ex writes fun text => ?_
    x86_block text 610
    exact last _ _ _ text rfl rfl rfl rfl
  | true =>
    have on : condWord true outer = 1 := by rw [condWord, open_]; rfl
    have off : condWord (!true) outer = 0 := by rw [condWord, open_]; rfl
    rw [off, on, ite_eq_left (by decide)]
    x86_block text 610
    x86_block text 610
    x86_norm [last_slot]
    refine store_next text ex writes fun text => ?_
    exact last _ _ _ text rfl rfl rfl rfl

/-- The dispatcher switches the innermost conditional for OP_ELSE. -/
theorem dispatch_else (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 8 + d ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Handles (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs 103 := by
  refine dispatch_inline known (off := 555) (by decide +kernel) fun v s op h => ?_
  have kind : Opcode.ofByte v.op = .opElse := by rw [op]; decide
  have engine := h.given.holds.engine
  have vm : s.regs 0 = j.pl.vm := h.args.1
  have text := (known _ _ h.given.extra).code.2.2
  have ex := (known _ _ h.given.extra).code.1
  dsimp only at text ex
  have read (o : Nat) (fits : o + 8 ≤ 440) :
      UserSpan j.p.readable (j.pl.vm + BitVec.ofNat 64 o) 8 :=
    h.user.read (engine.read.field o 8 fits)
  rcases shape : v.st.conditions with _ | ⟨c, outer⟩
  · have count : readLE s.mem (j.pl.vm + 360#64) 8 = 0 := by
      have := h.given.holds.record.2.1
      rwa [shape] at this
    have run : CheckedArrives j.p s fun t =>
        Runs (btcdAMD64DispatchOpcodeBase + word 616) (v.a.sp - word 104) v.g t ∧
          t.regs 3 = s.regs 3 ∧ t.mem = s.mem := by
      obtain ⟨q, eq⟩ : ∃ q, v.a.sp - word 104 = q := ⟨_, rfl⟩
      rw [eq]
      refine from_pc h.run.pc ?_
      x86_block text 616
      x86_norm [vm, count]
      exact ⟨read 360 (by decide), by dsimp only; decide, _, .refl, ⟨rfl, h.run.stack.trans eq,
        h.run.thread, h.run.low, h.run.high⟩, rfl, rfl⟩
    exact .block run fun t ⟨run, at_, mem⟩ => fail_four known code deep fee h else_asks else_fills
      else_ends (n := 0) (by decide +kernel) (by decide) (by decide)
      (unbalanced_rule (j := j.under 104) (.inl kind) shape) run (at_.trans h.args.2.1) mem
  refine .block (else_run h known shape rfl) fun t ⟨run, nil, mem⟩ =>
    .done ⟨722, 0, by decide +kernel, run, ?_⟩
  rw [nil, mem, else_rule (j := j) kind shape]
  rcases open_ : outer.all id with _ | _
  · exact Given.unflipped (j := j.under 104) h.given shape open_
  exact Given.flip (j := j.under 104) h.given shape

private theorem one_less (n : Nat) : word (n + 1) + 18446744073709551615#64 = word n := by
  rw [word, word, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 n = w
  bv_decide

/-- The block of OP_ENDIF with an open conditional. -/
private theorem endif_run (h : AtBlock j v 728 s)
    (known : ∀ I m, j.extra I m → Dispatches j.p I m) (shape : v.st.conditions = c :: outer)
    {q : Word} (eq : v.a.sp - word 104 = q) :
    CheckedArrives j.p s (NilAt 860 q v.g
      (storeLE 8 s.mem (j.pl.vm + 360) (word outer.length))) := by
  have engine := h.given.holds.engine
  have vm : s.regs 0 = j.pl.vm := h.args.1
  have text := (known _ _ h.given.extra).code.2.2
  have ex := (known _ _ h.given.extra).code.1
  dsimp only at text ex
  have read : UserSpan j.p.readable (j.pl.vm + 360#64) 8 :=
    h.user.read (engine.read.field 360 8 (by decide))
  have write : UserSpan j.p.writable (j.pl.vm + 360#64) 8 :=
    h.user.write (engine.write.field 360 8 (by decide))
  obtain ⟨-, count, few, small, -⟩ := h.given.last shape
  change readLE s.mem (j.pl.vm + 360#64) 8 = word (outer.length + 1) at count
  have less := one_less outer.length
  refine from_pc h.run.pc ?_
  x86_block text 758
  x86_norm [vm, count]
  refine ⟨read, ?_⟩
  rw [ite_eq_right (some_open _ (by omega))]
  x86_block text 752
  x86_norm [vm, less]
  refine store_next text ex write fun text => ?_
  x86_block text 857
  x86_block text 860
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, h.run.stack.trans eq, h.run.thread, h.run.low,
    h.run.high⟩, rfl, rfl⟩

/-- The dispatcher closes the innermost conditional for OP_ENDIF. -/
theorem dispatch_endif (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 8 + d ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Handles (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs 104 := by
  refine dispatch_inline known (off := 728) (by decide +kernel) fun v s op h => ?_
  have kind : Opcode.ofByte v.op = .endIf := by rw [op]; decide
  rcases shape : v.st.conditions with _ | ⟨c, outer⟩
  · have vm : s.regs 0 = j.pl.vm := h.args.1
    have text := (known _ _ h.given.extra).code.2.2
    have ex := (known _ _ h.given.extra).code.1
    dsimp only at text ex
    have read : UserSpan j.p.readable (j.pl.vm + 360#64) 8 :=
      h.user.read (h.given.holds.engine.read.field 360 8 (by decide))
    have count : readLE s.mem (j.pl.vm + 360#64) 8 = 0 := by
      have := h.given.holds.record.2.1
      rwa [shape] at this
    have run : CheckedArrives j.p s fun t =>
        Runs (btcdAMD64DispatchOpcodeBase + word 758) (v.a.sp - word 104) v.g t ∧
          t.regs 3 = s.regs 3 ∧ t.mem = s.mem := by
      obtain ⟨q, eq⟩ : ∃ q, v.a.sp - word 104 = q := ⟨_, rfl⟩
      rw [eq]
      refine from_pc h.run.pc ?_
      x86_block text 758
      x86_norm [vm, count]
      exact ⟨read, by dsimp only; decide, _, .refl, ⟨rfl, h.run.stack.trans eq,
        h.run.thread, h.run.low, h.run.high⟩, rfl, rfl⟩
    exact .block run fun t ⟨run, at_, mem⟩ => fail_four known code deep fee h endif_asks endif_fills
      endif_ends (n := 0) (by decide +kernel) (by decide) (by decide)
      (unbalanced_rule (j := j.under 104) (.inr kind) shape) run (at_.trans h.args.2.1) mem
  refine .block (endif_run h known shape rfl) fun t ⟨run, nil, mem⟩ =>
    .done ⟨860, 0, by decide +kernel, run, ?_⟩
  rw [nil, mem, endif_rule (j := j) kind shape]
  exact Given.close (j := j.under 104) h.given shape

end BtcLean.Impl.ISA.X86.Loop
