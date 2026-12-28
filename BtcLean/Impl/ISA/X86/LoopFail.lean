import BtcLean.Impl.ISA.X86.LoopErrors
import BtcLean.Impl.ISA.X86.LoopInline
/-!
  # The errors of btcd's x86-64 dispatcher

  The dispatcher returns an error itself for OP_RETURN, for the reserved opcodes
  and for the bytes above OP_CHECKSIGADD.

  Checked claims:
  * Each block asks for its message and for the conversion with the correct
    arguments.
  * For each of these opcodes the dispatcher returns an error, as the Script
    rule says.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData amdData record word)
open BtcLean.Script (Opcode ScriptError)

set_option maxRecDepth 65536

/-- The frame of the dispatcher and its argument slots. -/
abbrev dispatchLayout : Layout := ⟨104, 40⟩

/-- From offset `off` the block of an error loads the interface of a script
error and goes to the end of the block at offset `back`. -/
def Ends (off back : Nat) : Prop :=
  ∀ {p : Permissions} {sp g : Word} {I : Word → Prop} {m : Memory} {s : State},
    Linked p I m (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode) →
    BtcLean.Impl.Btcd.RiscV.Text.Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode
      s.mem →
    Runs (btcdAMD64DispatchOpcodeBase + word off) sp g s →
    CheckedArrives p s fun u => Runs (btcdAMD64DispatchOpcodeBase + word back) sp g u ∧
      u.regs 0 = btcdAMD64ErrorITabBase ∧ u.mem = s.mem

/-- Decode the stores of an error block. -/
macro (name := dispatchFill) "dispatch_fill" : tactic => `(tactic| (
  intro p H sp g link depth cost I start first s linked user deep h run
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 72 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 80 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 88 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, _, _, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩))

/-- Decode a block that joins the name of the opcode to a message. -/
macro (name := dispatchAsk) "dispatch_ask" : tactic => `(tactic| (
  intro p H sp g link op depth cost I start first s linked user deep h run at_ name size
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd, at_]
  exact ⟨user.read name, user.read size, h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl,
    rfl, rfl, rfl, rfl⟩))

/-- Decode the end of an error block up to the offset `back`. -/
macro "dispatch_end " back:num : tactic => `(tactic| (
  intro p sp g I m s linked text run
  have ex := linked.1
  dsimp only at ex
  refine from_pc run.pc ?_
  x86_block text $back
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    rfl⟩))

private theorem return_fills : Fills btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode
    dispatchLayout 891 938 72 := by dispatch_fill

private theorem return_ends : Ends 938 948 := by dispatch_end 948

private theorem reserved_asks : AsksTwo btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode
    dispatchLayout 1547 1574 0xadacbe 35 := by dispatch_ask

private theorem reserved_fills : Fills btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode
    dispatchLayout 1574 1610 72 := by dispatch_fill

private theorem reserved_ends : Ends 1610 1620 := by dispatch_end 1620

private theorem invalid_asks : AsksTwo btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode
    dispatchLayout 2847 2874 0xad9c46 34 := by dispatch_ask

private theorem invalid_fills : Fills btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode
    dispatchLayout 2874 2910 72 := by dispatch_fill

private theorem invalid_ends : Ends 2910 2920 := by dispatch_end 2920

variable {j : Job} {lib : Library} {v : Visit} {s t u : State} {op : UInt8} {e : ScriptError}
  {off next last back n len d cost : Nat} {text : Word}

/-- The frame of the dispatcher at one of its blocks. -/
theorem AtBlock.kept (h : AtBlock j v off s) :
    Kept j.p j.H dispatchLayout (v.a.sp - word 104) v.g (v.a.depth - 104) v.I s.mem s.mem
      [(104, 8, readLE s.mem v.a.sp 8)] 0 s.mem := by
  have deep : j.need + 104 ≤ v.a.depth := h.given.area.1
  have top : v.a.top = 48 := h.given.area.2
  exact Kept.under (L := dispatchLayout) (d := v.a.depth - 104) h.given.frame
    (show 104 + (v.a.depth - 104) ≤ v.a.depth by omega) (show 8 + 40 ≤ v.a.top by omega) (by decide)

/-- A block that returned from the conversion ends with the error of the Script
rule. -/
theorem AtBlock.fail (h : AtBlock j v off s) (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (ends : Ends last back) (resumes : Resumes back n)
    (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error e)
    (run : Runs (btcdAMD64DispatchOpcodeBase + word last) (v.a.sp - word 104) v.g t)
    (k : Kept j.p j.H dispatchLayout (v.a.sp - word 104) v.g (v.a.depth - 104) v.I s.mem s.mem
      [(104, 8, readLE s.mem v.a.sp 8)] cost t.mem) (fee : cost ≤ j.fee) :
    Served j.p lib (AtLeave j v s) t := by
  have deep : j.need + 104 ≤ v.a.depth := h.given.area.1
  have code := (known _ _ h.given.extra).code
  refine .block (ends code (code.now k.frame) run) fun u ⟨run, bad, same⟩ =>
    .done ⟨back, n, resumes, run, ?_⟩
  rw [rule]
  refine .fails ?_ (by
    rw [bad]
    change btcdAMD64ErrorITabBase ≠ 0
    decide)
  rw [same]
  exact (Kept.over (L := dispatchLayout) h.given.frame k (show 104 ≤ v.a.depth by omega)).wider
    (fun r mem => by obtain rfl := List.mem_singleton.mp mem; exact .head _) fee

/-- A block with a constant message. -/
theorem fail_fixed (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 8 + d ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) (h : AtBlock j v off s)
    (fills : Fills btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode dispatchLayout off next 72)
    (ends : Ends next back) (resumes : Resumes back n)
    (canonical : (btcdAMD64DispatchOpcodeBase + word next).toNat < 2 ^ 47)
    (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error e) :
    Served j.p lib (AtLeave j v s) s := by
  have big : j.need + 104 ≤ v.a.depth := h.given.area.1
  have := fee 0 (by decide)
  have room : j.fee ≤ j.H.room s.mem := h.given.enough
  exact fail_fill (code _ _ h.given.extra) (known _ _ h.given.extra).code h.user fills canonical
    (by omega) (by decide) h.kept h.run (by omega) fun t run k =>
      h.fail known ends resumes rule run k (by omega)

/-- A block that joins the name of the opcode to its message. -/
theorem fail_named (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 8 + d ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) (h : AtBlock j v off s)
    (asks : AsksTwo btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode dispatchLayout off next text
      len)
    (fills : Fills btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode dispatchLayout next last 72)
    (ends : Ends last back) (resumes : Resumes back n) (at_ : InData amdData text (word len))
    (short : len ≤ 40) (canonical : (btcdAMD64DispatchOpcodeBase + word next).toNat < 2 ^ 47)
    (canonical' : (btcdAMD64DispatchOpcodeBase + word last).toNat < 2 ^ 47)
    (rule : opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error e) :
    Served j.p lib (AtLeave j v s) s := by
  have big : j.need + 104 ≤ v.a.depth := h.given.area.1
  have room : j.fee ≤ j.H.room s.mem := h.given.enough
  have code' := known _ _ h.given.extra
  exact fail_two (code _ _ h.given.extra) code'.code h.user asks fills at_ short canonical
    canonical' (by omega) (by decide) h.kept h.run h.args.2.1 code'.table
    (fun n le => by have := fee n le; omega) fun n le t run k =>
      h.fail known ends resumes rule run k (by have := fee n le; omega)

private theorem reserved_table : ∀ op ∈ [(80 : UInt8), 98, 101, 102, 137, 138],
    leaf op = 1547 ∧ (Opcode.ofByte op = .invalid ∨ Opcode.ofByte op = .verIf) := by
  decide +kernel

private theorem invalid_table : ∀ i : Fin 69, leaf (UInt8.ofNat (187 + i)) = 2847 ∧
    Opcode.ofByte (UInt8.ofNat (187 + i)) = .invalid := by decide +kernel

/-- An invalid opcode fails in every branch that reaches the dispatcher. -/
theorem bad_rule {m : Memory} (given : Given j v m)
    (kind : Opcode.ofByte v.op = .invalid ∨ Opcode.ofByte v.op = .verIf) :
    opcodeRule j.ctx v.op v.data.bytes v.next v.st = .error .badOpcode := by
  rcases kind with kind | kind
  · rw [(given.executed (by rw [kind]; rfl)).2, kind]
    rfl
  · simp only [opcodeRule, kind, Script.Interpreter.execute, Script.Interpreter.conditional,
      ite_self]

/-- The reserved opcodes return an error. -/
theorem dispatch_reserved (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 8 + d ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee)
    (one : op ∈ [(80 : UInt8), 98, 101, 102, 137, 138]) :
    Handles (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  obtain ⟨at_, kind⟩ := reserved_table op one
  refine dispatch_inline known at_ fun v s same h => ?_
  subst same
  exact fail_named known code deep fee h reserved_asks reserved_fills reserved_ends (n := 0)
    (by decide +kernel) (by unfold InData; decide +kernel) (by decide) (by decide) (by decide)
    (bad_rule (j := j.under 104) h.given kind)

/-- The opcodes above OP_CHECKSIGADD return an error. -/
theorem dispatch_invalid (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 8 + d ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) (high : 187 ≤ op.toNat) :
    Handles (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  have small := op.toNat_lt
  have table := invalid_table ⟨op.toNat - 187, by omega⟩
  rw [show 187 + (op.toNat - 187) = op.toNat by omega, UInt8.ofNat_toNat] at table
  refine dispatch_inline known table.1 fun v s same h => ?_
  subst same
  exact fail_named known code deep fee h invalid_asks invalid_fills invalid_ends (n := 0)
    (by decide +kernel) (by unfold InData; decide +kernel) (by decide) (by decide) (by decide)
    (bad_rule (j := j.under 104) h.given (.inl table.2))

/-- OP_RETURN returns an error. -/
theorem dispatch_return (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (code : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (deep : 8 + d ≤ j.need)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Handles (j.under 104) lib btcdAMD64DispatchOpcodeBase dispatchArgs 106 := by
  refine dispatch_inline known (off := 891) (by decide +kernel) fun v s op h => ?_
  refine fail_fixed known code deep fee h return_fills return_ends (n := 0) (by decide +kernel)
    (by decide) (e := .opReturn) ?_
  refine (h.given.executed (by rw [op]; decide)).2.trans ?_
  rw [op]
  rfl

end BtcLean.Impl.ISA.X86.Loop
