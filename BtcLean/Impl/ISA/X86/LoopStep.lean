import BtcLean.Impl.ISA.X86.LoopEvery
import BtcLean.Impl.ISA.X86.LoopExecute
import BtcLean.Impl.ISA.X86.LoopStepCall

/-!
  # One opcode in btcd's Step on x86-64

  Step calls the tokenizer and executeOpcode and checks the size of the two
  stacks. The proof takes the theorem about executeOpcode and joins it with the
  blocks of Step.

  Checked claims:
  * If the function proofs hold, then executeOpcode does what the Script rule
    says for every opcode.
  * Before the end of a script Step does what one step of the Script rule does,
    for every opcode and every state of the loop.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (DisjointRead Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (puts puts_changes puts_new puts_old)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (Published SliceHeader record word)
open BtcLean.Script (ScriptError Token)

set_option maxRecDepth 65536

/-- executeOpcode does what the Script rule says at every visit. -/
def Executing (j : Job) (lib : Library) : Prop :=
  ∀ (v : Visit) (s : State), AtExecute j v s → Served j.p lib (fun t => Back s t ∧
    After j v s.mem (fetchRule j.ctx v) (t.regs 0) t.mem) s

/-- With the function proofs executeOpcode does so. -/
theorem execute_every {j : Job} {lib : Library} {d : Nat} (h : Obligations j lib d)
    (code : ∀ I m, j.extra I m → Executes j.p I m) : Executing (j.under 192) lib :=
  fun _ _ e => execute_runs (j := j.under 112) (d := d) ⟨fun I m x => ⟨code I m x, h.error I m x⟩,
    by have := h.deep; change d ≤ j.need + 112; omega, h.message⟩ (dispatch_every h) e

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {s : State} {t : Token}
  {rest : List UInt8} {link vm sp : Word}

namespace Stepping

/-- The state after an error of Step. The word `link` is the return address. -/
def Refused (sp g link : Word) (t : State) : Prop :=
  Runs link (sp + 8) g t ∧ t.regs 3 ≠ 0

/-- A block of Step with an error value returns an error. -/
theorem fails {a : StackArea} {g : Word} {I : Word → Prop} {off next d : Nat} {p : Permissions}
    {H : GoHeap} (step : Linked p I s.mem (btcdAMD64EngineStepBase, btcdAMD64EngineStep))
    (error : ErrorCode p lib H d I s.mem) (user : Canonical p) (f : GoFrame p H a g I s.mem s.mem)
    (deep : 256 + d ≤ a.depth) (top : 16 ≤ a.top)
    (fills : Fills btcdAMD64EngineStepBase btcdAMD64EngineStep stepLayout off next 208)
    (ends : Ends next) (low : (btcdAMD64EngineStepBase + word next).toNat < 2 ^ 47)
    (run : Runs (btcdAMD64EngineStepBase + word off) (a.sp - word 248) g s)
    (canonical : (readLE s.mem a.sp 8).toNat < 2 ^ 47) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Refused a.sp g (readLE s.mem a.sp 8) t ∧
      GoSpent H a.sp [(a.sp + word 8, 8)] (H.charge 24) s.mem t.mem) s := by
  have b := Kept.under (L := stepLayout) (d := 8 + d) f (by change 248 + (8 + d) ≤ _; omega)
    (by change 8 + 8 ≤ _; omega) rfl
  refine fail_fill error step user fills low (by omega) (by decide) b run (by omega)
    fun t run1 b1 => ?_
  refine .block (ends step user canonical b1 run1) fun u ⟨run2, bad, mem⟩ => .done ⟨⟨?_, ?_⟩, ?_⟩
  · rwa [show a.sp - word 248 + word 256 = a.sp + 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at run2
  · rw [bad]
    decide
  · rw [mem]
    have := Kept.over f b1 (by change 248 ≤ _; omega)
    rwa [Nat.zero_add] at this

end Stepping

/-- What the proof of Step needs besides the state of the loop. The runtime
calls get `d` bytes of the stack. -/
structure StepNeeds (j : Job) (lib : Library) (d : Nat) : Prop where
  /-- The code of Step and of the tokenizer with its tables. -/
  code : ∀ I m, j.extra I m → StepCode j.p I m
  /-- The code and the runtime calls for a script error. -/
  error : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m
  /-- executeOpcode does what the rule says. -/
  runs : Executing j lib
  /-- The stack for the tokenizer and the runtime. -/
  deep : 112 ≤ j.need ∧ d ≤ j.need
  /-- The number of scripts is a signed number. -/
  few : j.pl.count < 2 ^ 63

/-- Step returned an error. The memory changed only where the loop may write. -/
def Rejects (j : Job) (w : Turn) (s t : State) : Prop :=
  Stepping.Refused w.a.sp w.g (readLE s.mem w.a.sp 8) t ∧
    ∃ cost, GoSpent j.H w.a.sp
      (loopWords w.a.sp j.pl.vm ++ cells j.pl w.conds w.room j.ctx.sigVersion) cost s.mem t.mem

/-- After an opcode Step is at its test for the end of the script. -/
def Stepped (j : Job) (w w' : Turn) (s t : State) : Prop :=
  Runs (btcdAMD64EngineStepBase + word 383) (w.a.sp - word 248) w.g t ∧ t.regs 0 = j.pl.vm ∧
    Keeps (readLE s.mem w.a.sp 8) j.pl.vm w.a.sp t.mem ∧
    Ready (j.under 256) w' t.mem ∧ ∃ cost, Went (j.under 256) w w' cost s.mem t.mem

open Stepping in
/-- Before the end of the script Step does one step of the Script rule. -/
theorem step_opcode {d : Nat} (N : StepNeeds j lib d) (h : AtCall j w s)
    (roomy : Roomy j.pl w.st t.opcode)
    (spare : j.H.charge 24 ≤ w.spare) (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest))
    (left : Spend.Parses rest) :
    Served j.p lib (fun u =>
        (∃ e, Script.Interpreter.step j.ctx t (w.pos + t.byteSize) w.st = .error e ∧
          Rejects j w s u) ∨
        ∃ w', Script.Interpreter.step j.ctx t (w.pos + t.byteSize) w.st = .ok w'.st ∧
          w'.pos = w.pos + t.byteSize ∧ Stepped j w w' s u) s := by
  have ready := h.primed
  have deep : j.need + 256 ≤ w.a.depth := ready.area.1
  have top : 16 ≤ w.a.top := ready.area.2
  have ⟨tall, tall'⟩ := N.deep
  have user := h.user
  refine .block (step_calls N.code tall N.few h lt read) fun c r => ?_
  have there := r.entry.decoded
  have token := r.token
  have total := r.spent
  obtain ⟨_, _, frame2, holds2⟩ := ready.holds.between ready.frame top total
  refine (N.runs _ _ ⟨r.entry, roomy⟩).bind fun o ⟨back, after⟩ => ?_
  obtain ⟨run3, keeps3⟩ := r.returns h back after.spent holds2.cells_off
  have extra3 : j.extra w.I o.mem := j.steady _ _ _ o.mem there.extra fun x mem =>
    ⟨mem, (there.holds.inputs (J := w.I) there.frame there.area.2.ge after.spent x mem).2⟩
  have code3 := N.code _ _ extra3
  have area1 : UserSpan j.p.readable (w.a.sp - word 248) 264 := by
    have low := frame2.callee (k := 248) (d := w.a.depth - 248) (top := 264) (by omega) (by omega)
      rfl
    exact user.read (low.held.base low.held.read)
  have home : w.a.sp - word 248 + word 256 = w.a.sp + 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have moved := after.stretch ready (by decide) total
  cases res : fetchRule j.ctx (w.fetched j 256 t) with
  | error e =>
    rw [res] at after
    refine Served.block (stops code3.step.2.2 code3.step.1 run3 after.bad area1 (by
      rw [keeps3.1]
      exact h.canonical)) fun x ⟨run4, bad, mem4⟩ =>
        .done (.inl ⟨e, step_error res, ⟨?_, ?_⟩,
          j.fee + j.hoard w.st.validationWeight w.room, ?_⟩)
    · rwa [keeps3.1, home] at run4
    · rw [bad]
      exact after.bad
    · rw [mem4]
      exact moved
  | ok new =>
    rw [res] at after
    obtain ⟨nil, J, conds, room, _, land⟩ :=
      after.landed ready (by decide) total ⟨there, roomy⟩ token
    have e3 := land.holds.engine
    obtain ⟨items, main, depth, few, _⟩ := land.holds.stack
    obtain ⟨others, alt, depth', few', _⟩ := land.holds.altStack
    have low3 := land.frame.callee (k := 248) (d := w.a.depth - 248) (top := 264) (by omega)
      (by omega) rfl
    have count : new.stack.length = items.length := by rw [main, List.length_map]
    have count' : new.altStack.length = others.length := by rw [alt, List.length_map]
    by_cases fits : items.length + others.length ≤ 1000
    · refine Served.block (counts code3.step.2.2 code3.step.1 user run3 nil area1 keeps3.2.2
        e3.read e3.write depth depth' fits) fun x ⟨run4, zero, y, mem4⟩ => ?_
      have own := land.holds.steps.1
      have store : GoSpent j.H w.a.sp [(w.a.sp + word 8, 8), (j.pl.vm + 160, 8)] 0 o.mem
          (storeLE 8 o.mem (j.pl.vm + 160) y) := .store own (by simp)
          (.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
      obtain ⟨ready', went⟩ := land.ready ready lt read left res (by omega) store
      rw [← mem4] at ready' went
      refine .done (.inr ⟨_, step_ok res (by omega), rfl, run4, zero, ?_, ready', _,
        went⟩)
      have away (off : Nat) (inner : off + 8 ≤ 264) :
          readLE x.mem (w.a.sp - word 248 + word off) 8 =
            readLE o.mem (w.a.sp - word 248 + word off) 8 := by
        rw [mem4]
        exact ((own.callee land.frame (k := 248) (d := w.a.depth - 248) (top := 264) (by omega)
          (by omega)).frame low3 (off := off) (l := 8) inner).flip.read_store _ _
      exact ⟨(away 248 (by decide)).trans keeps3.1, (away 232 (by decide)).trans keeps3.2.1,
        (away 256 (by decide)).trans keeps3.2.2⟩
    · have bound := e3.wide.2
      have limit : others.length ≤ 1000 := few'
      have rows : items.length ≤ j.pl.rows := few
      refine Served.block (exceeds code3.step.2.2 code3.step.1 user run3 nil area1 keeps3.2.2
        e3.read depth depth' (by omega) (by omega)) fun x ⟨run4, mem4⟩ => ?_
      have enough : (j.ctx.script.length - w.pos) * j.fee +
        j.hoard w.st.validationWeight w.room + w.spare ≤ j.H.room s.mem := ready.enough
      have one : j.fee ≤ (j.ctx.script.length - w.pos) * j.fee :=
        Nat.le_mul_of_pos_left _ (by omega)
      have used := moved.grown.room
      have link : readLE o.mem w.a.sp 8 = readLE s.mem w.a.sp 8 := by
        have := keeps3.1
        rwa [show w.a.sp - word 248 + word 248 = w.a.sp from BitVec.sub_add_cancel _ _] at this
      have extra4 := j.steady _ (fun x => w.I x ∨ J x) _ o.mem extra3 fun x mem =>
        ⟨.inl mem, rfl⟩
      rw [← mem4] at link land extra4 moved used
      refine (fails (N.code _ _ extra4).step (N.error _ _ extra4) user land.frame (by omega) top
        large_fills large_ends (by decide) run4 (by rw [link]; exact h.canonical)
        (by omega)).mono fun z ⟨bad, spent⟩ => ?_
      rw [link] at bad
      exact .inl ⟨_, step_large res (by omega), bad, _, moved.trans (spent.wider (fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact List.mem_append_left _ (.head _)) le_rfl)⟩

end BtcLean.Impl.ISA.X86.Loop
