import BtcLean.Impl.ISA.X86.InterpreterHelperNumberCall
import BtcLean.Impl.ISA.X86.InterpreterStackOpcode
import BtcLean.Impl.ISA.X86.InterpreterTimelockSpend

/-!
  # CHECKLOCKTIMEVERIFY and CHECKSEQUENCEVERIFY on x86-64

  Both opcodes leave the stack unchanged. Core reads the top element as a
  number of at most five bytes and asks the signature checker.

  Checked claims:
  * `checkLockTimeRuns`, `checkSequenceRuns`: the handler has the result of
    the reference on every stack that passed the size check. It makes no
    request for storage.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState Opcode ScriptError ScriptNum.read SpendContext)
open BtcLean.Script.ScriptNum (abs_lt_of_read_eq_some)
open StackBlock (spots)

set_option maxRecDepth 65536

namespace Timelock

/-- The opcode. -/
def byte : Timelock → UInt8
  | lockTime => 0xb1
  | sequence => 0xb2

/-- The flag of the reference. -/
def on (c : Timelock) (flags : Script.Flags) : Bool :=
  match c with
  | lockTime => flags.checkLockTimeVerify
  | sequence => flags.checkSequenceVerify

/-- Core's flag word has the same flag. -/
theorem enabled_argument (c : Timelock) (flags : Script.Flags) :
    c.enabled (Eval.Consensus.argument flags) = c.on flags := by
  cases flags
  cases c <;> decide +revert +kernel

/-- The two opcodes of the reference differ in the flag, the check and the
operands that they ignore. -/
def rule (c : Timelock) (flags : Script.Flags) (check : Int → Bool) (s : ExecState) :
    Except ScriptError ExecState :=
  if !c.on flags then .ok s else
  match s.stack with
  | [] => .error .invalidStackOperation
  | top :: _ =>
    match ScriptNum.read false 5 top with
    | none => .error .invalidNumber
    | some v =>
      if v < 0 then .error .negativeLockTime
      else if c.ignored v then .ok s
      else if check v then .ok s
      else .error .unsatisfiedLockTime

/-- The check of the reference. -/
def check (c : Timelock) (ctx : SpendContext) : Int → Bool :=
  match c with
  | lockTime => ctx.checkLockTime
  | sequence => ctx.checkSequence

/-- The reference runs this rule. -/
theorem execute_eq (c : Timelock) (d : Context) (ctx : SpendContext) (data : List UInt8)
    (next : Nat) (s : ExecState) (checker : d.checker = ctx.signatureChecker none none) :
    Script.Interpreter.execute d data next (Opcode.ofByte c.byte) s =
      c.rule d.flags (c.check ctx) s := by
  cases c
  · change Script.Interpreter.checkLockTimeVerify d s = _
    unfold Script.Interpreter.checkLockTimeVerify
    rw [checker]
    rfl
  · change Script.Interpreter.checkSequenceVerify d s = _
    unfold Script.Interpreter.checkSequenceVerify
    rw [checker]
    rfl

/-- Its check has the answer for the fields of the transaction. -/
theorem check_eq (c : Timelock) {ctx : SpendContext} {input : TxIn} {v : Int}
    (found : ctx.input = some input) :
    c.check ctx v = c.answer ctx.tx.body.version.toBitVec ctx.tx.body.lockTime.toBitVec
      input.sequence.toBitVec v := by
  cases c
  · exact Spend.checkLockTime_answer found
  · exact Spend.checkSequence_answer found

end Timelock

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out table tx cache back : Word} {E : EvalCall}
  {g : Nat → Word} {mine os : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags}
  {version : Script.SigVersion} {v : Int} {bit : Bool} {c : Timelock}

/-- The loop continues after the opcode. -/
private theorem passed (h : Stage H S base start E mine k m n old room last out cap rows [])
    (at_ : PassedAt fs E.sp E.script m u) (df : u.directionFlag = false)
    (next : Going p H lib post S base start fs E mine k n (stackItems rows)) :
    Served p lib post u := by
  obtain ⟨pc, tls, top, frame, script, same⟩ := at_
  exact next u _ _ _ _ _ _ ⟨pc, top, frame, script, tls, df⟩ rfl (same.symm ▸ h)

/-- The first two words of the checker's method table lead to its methods. -/
private theorem methodEntry (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (work : HeapWork H S base m mine k) (c : Timelock) :
    UserSpan p.readable (table + c.place) 8 ∧ readLE m (table + c.place) 8 = c.method.base := by
  have entries := spend.timelocks
  cases c
  · exact ⟨entries.read.head 8 (by decide), (work.read (entries.own.head 8 (by decide))
      (entries.away.mono_right (Part.head (by decide : 8 ≤ 16))).reads).trans entries.lockTime⟩
  · have at_ : table + 16#64 + BitVec.ofNat 64 8 = table + Timelock.sequence.place := by
      rw [BitVec.add_assoc]
      rfl
    have read := entries.read.field 8 8 (by decide)
    have same := work.read (entries.own.field 8 8 (by decide))
      (entries.away.reads.field 8 8 (by decide : 8 + 8 ≤ 16))
    rw [at_] at read same
    exact ⟨read, same.trans entries.sequence⟩

/-- Changes in some slots do not reach another slot. -/
private theorem slot_clear {o : Word} {i : Nat} (gap : ∀ z ∈ os, SlotsApart z (o, i)) :
    Clear (spots E.sp os) (E.sp + o) i :=
  Clear.apart (r := (E.sp + o, i)) (List.forall_mem_map.mpr fun z mem => (gap z mem).spots)

/-- A call of the method answers as the reference and keeps the state of the
interpreter. -/
private theorem methodCall (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (h : Stage H S base start E mine k m n old room last out cap rows [])
    (call : Calling E.sp fs g m c.method.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (r7 : u.regs 7 = E.checker) (r6 : u.regs 6 = E.sp + c.slot)
    (number : readLE m (E.sp + c.slot) 8 = BitVec.ofInt 64 v) (pos : 0 ≤ v) (high : v < 2 ^ 63)
    (next : ∀ w, CallSite E.sp fs g back w →
      (w.regs 0).truncate 8 = (if c.check ctx v then 1#8 else 0#8) →
      Stage H S base start E mine k w.mem n old room last out cap rows [] → Served p lib post w) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨input, found⟩ : ∃ input, ctx.input = some input :=
    ⟨_, List.getElem?_eq_getElem spend.spend.valid⟩
  have linkKeep := link_changes call
  have stage := h.changes fixed linkKeep (by decide) (by decide)
  have slotFit : (c.slot + BitVec.ofNat 64 65760).toNat + 8 ≤ 65760 + 1856 + 0 := by
    cases c <;> decide
  have linkApart : ∀ z ∈ [((18446744073709551608#64 : Word), 8)], SlotsApart z (c.slot, 8) := by
    cases c <;> decide
  have number' : readLE u.mem (E.sp + c.slot) 8 = BitVec.ofInt 64 v :=
    (linkKeep.read (slot_clear linkApart)).trans number
  obtain ⟨reads, one, two, three⟩ := timelockReads fixed spend stage.work found
    (room'.load c.slot 8 slotFit) number' pos high
  have callApart : ∀ z ∈ timelockSlots, SlotsApart z (c.slot, 8) := by cases c <;> decide
  have four : Clear (spots E.sp timelockSlots) (E.sp + c.slot) 8 := slot_clear callApart
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  have guardAt := (fixed.ses.canary stage.work).trans fixed.guard
  have helpers' := helpers.work fixed.ses stage.work
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, mem, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  obtain ⟨-, w, walk, pcW, topW, keptW, tlsW, keep, answer⟩ := c.body (f := f) helpers' room' top
    user linkAt guardAt fixed.ses.tls (fixed.frame.guard fixed.ses) r7 r6 reads one two three four
  rw [← c.check_eq found] at answer
  exact .code walk (next w ⟨pcW, topW, fun j mem => (keptW j mem).trans (kept j mem), tlsW,
    walk.direction.trans df⟩ answer (stage.changes fixed keep (by decide) (by decide)))

/-- The handler after the call that reads the number. -/
private theorem timelockAsk (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (site : EvalSite fs E (evalEntry + BitVec.ofNat 64 c.read) u)
    (hold : u.regs 3 = E.sp + c.slot)
    (number : readLE u.mem (E.sp + c.slot) 8 = BitVec.ofInt 64 v)
    (low : -2 ^ 63 ≤ v) (high : v < 2 ^ 63)
    (negative : v < 0 → Failing p H lib post S base start fs E mine k 20)
    (good : 0 ≤ v → (c.ignored v || c.check ctx v) = true →
      Going p H lib post S base start fs E mine k n (stackItems rows))
    (bad : 0 ≤ v → (c.ignored v || c.check ctx v) = false →
      Failing p H lib post S base start fs E mine k 21) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have write := err_write fixed
  have object := spend.spend.object
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  have signed : (BitVec.ofInt 64 v).toInt = v := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have tableAt : readLE u.mem E.checker 8 = table :=
    (h.work.read (object.own.head 8 (by decide))
      (object.away.mono_right (Part.head (by decide : 8 ≤ 40))).reads).trans
      object.method
  have entry := methodEntry spend h.work c
  obtain ⟨-, t, path, state⟩ := site.arrives (timelockMethod (c := c) (v := v) linked room'
    site.top site.frame hold number signed (cell 72#64 8 E.checker (by simp [EvalCall.cells]))
    (object.read.head 8 (by decide)) tableAt entry.1 entry.2
    (cell 152#64 8 E.err (by simp [EvalCall.cells]))
    (cell 320#64 8 E.altFirst (by simp [EvalCall.cells]))
    (cell 328#64 8 E.altLast (by simp [EvalCall.cells])) fixed.errSome write)
  have df := path.direction.trans site.direction
  refine .code path ?_
  by_cases neg : v < 0
  · rw [ite_eq_left neg] at state
    exact Failing.next (j := 0) (negative neg) fixed h (site.script ▸ state) df (by decide)
  rw [ite_eq_right neg] at state
  by_cases ign : c.ignored v = true
  · rw [ite_eq_left ign] at state
    exact passed h (site.script ▸ state) df (good (by omega) (by rw [ign]; rfl))
  rw [ite_eq_right ign] at state
  obtain ⟨call, r7, r6⟩ := state
  -- the call of the method
  refine methodCall helpers fixed spend h call df (by cases c <;> decide) r7 r6 number (by omega)
    high fun w back answer whole => ?_
  have site' : EvalSite fs E (evalEntry + BitVec.ofNat 64 c.answered) w :=
    ⟨back.pc, back.top, (back.kept 5 (by decide)).trans site.frame,
      (back.kept 12 (by decide)).trans site.script, back.tls, back.direction⟩
  have cell (o : Word) (i : Nat) (x : Word) (mem : (o, i, x) ∈ E.cells) :
      readLE w.mem (E.sp + o) i = x := whole.cells _ mem
  obtain ⟨-, z, last_, final⟩ := site'.arrives (timelockEnd (c := c)
    (fixed.linked.work fixed.ses whole.work) room' site'.top site'.frame answer
    (cell 152#64 8 E.err (by simp [EvalCall.cells]))
    (cell 320#64 8 E.altFirst (by simp [EvalCall.cells]))
    (cell 328#64 8 E.altLast (by simp [EvalCall.cells])) fixed.errSome write)
  have dfz := last_.direction.trans site'.direction
  refine .code last_ ?_
  rw [Bool.not_eq_true] at ign
  cases result : c.check ctx v
  · rw [result, ite_eq_right Bool.false_ne_true] at final
    exact Failing.next (j := 0) (bad (by omega) (by rw [ign, result]; rfl)) fixed whole
      (site'.script ▸ final) dfz (by decide)
  · rw [result, ite_eq_left rfl] at final
    exact passed whole (site'.script ▸ final) dfz (good (by omega) (by rw [ign, result]; rfl))

/-- The handler of a timelock opcode has the result of the reference. -/
theorem timelockRuns (c : Timelock) : StackRuns 0 c.byte := by
  intro p H lib S base start fs E table tx cache ctx d encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have h := at_.stage
  have fixed := around.fixed
  have place : target c.byte = evalEntry + BitVec.ofNat 64 c.entry := by cases c <;> decide
  have site : EvalSite fs E (evalEntry + BitVec.ofNat 64 c.entry) u := place ▸ at_.site
  rw [c.execute_eq d ctx data next s around.checker] at numbers done
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have write := err_write fixed
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells])
  have flagsAt := cell 104#64 4 E.flags (by simp [EvalCall.cells])
  have errAt := cell 152#64 8 E.err (by simp [EvalCall.cells])
  have alt := cell 320#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := cell 328#64 8 E.altLast (by simp [EvalCall.cells])
  have flag : c.enabled E.flags = c.on d.flags := by
    rw [around.spend.flagsArg, c.enabled_argument]
  have few := at_.few
  unfold Timelock.rule at numbers done
  cases on : c.on d.flags
  · simp only [on, Bool.not_false, ↓reduceIte] at done
    obtain ⟨-, t, path, pc, tls, r4, r5, r12, r13, r15, r2, same⟩ := site.arrives
      (timelockSkip linked room' site.frame vecAt readVec h.stack.first h.stack.last (by omega)
        flagsAt (flag.trans on) alt altEnd)
    exact .code path (done t old room data out cap rows ⟨pc, r4.trans site.top,
      r5.trans site.frame, r12.trans site.script, tls, path.direction.trans site.direction⟩ r13
      r15 r2 at_.items (same.symm ▸ h))
  simp only [on, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← at_.items] at numbers done
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · obtain ⟨-, t, path, failed⟩ := site.arrives
      (timelockNothing linked room' site.top site.frame vecAt readVec h.stack.first
        (h.stack.last.trans (by simp)) flagsAt (flag.trans on) errAt alt altEnd fixed.errSome write)
    exact .code path (Failing.next (j := 0) done fixed h (site.script ▸ failed)
      (path.direction.trans site.direction) (by decide))
  rw [stackItems_snoc] at numbers done
  simp only [List.length_append, List.length_singleton] at few
  cases number : ScriptNum.read false 5 row.bytes with
  | none => exact absurd (by simp only [number]) numbers
  | some v =>
    simp only [number] at done
    have bound := abs_lt.mp (abs_lt_of_read_eq_some number)
    norm_num at bound
    obtain ⟨-, t, path, call, r7, r6, r2, r1⟩ := site.arrives
      (timelockNumber (count := front.length) linked room' site.top site.frame vecAt readVec
        h.stack.first (by simpa using h.stack.last) (by omega) flagsAt (flag.trans on)
        (cell 67#64 1 0 (by simp [EvalCall.cells])))
    refine .code path ?_
    refine (h.changes fixed (link_changes call) (by decide) (by decide)).numberCall
      around.services.helpers fixed call (path.direction.trans site.direction)
      (by cases c <;> decide) (by cases c <;> decide) (by cases c <;> decide) r7 (by simp) r6 r2
      r1 (by decide) (by simpa using number) fun w back value _ stage => ?_
    have kept {j : Nat} (mem : j ∈ calleeSaved) (other : j ≠ 3) : w.regs j = u.regs j :=
      (back.kept j mem).trans (by simp [put_apply, other])
    refine timelockAsk around.services.helpers fixed around.spend stage
      ⟨back.pc, back.top, (kept (by decide) (by decide)).trans site.frame,
        (kept (by decide) (by decide)).trans site.script, back.tls, back.direction⟩
      ((back.kept 3 (by decide)).trans (by simp [put_apply])) value (by omega) (by omega)
      (fun neg => ?_) (fun pos ok => ?_) fun pos fail => ?_
    · rwa [ite_eq_left neg] at done
    · rw [ite_eq_right (by omega)] at done
      have goal : Checking p H lib post S base start fs E mine k s.opCount s.stack := by
        by_cases ign : c.ignored v = true
        · rwa [ite_eq_left ign] at done
        · rw [Bool.not_eq_true] at ign
          rw [ign, Bool.false_or] at ok
          rwa [ign, ite_eq_right Bool.false_ne_true, ite_eq_left ok] at done
      exact Checking.going fixed (at_.items ▸ goal)
    · rw [Bool.or_eq_false_iff] at fail
      rwa [ite_eq_right (by omega), fail.1, ite_eq_right Bool.false_ne_true, fail.2,
        ite_eq_right Bool.false_ne_true] at done

/-- OP_CHECKLOCKTIMEVERIFY. -/
theorem checkLockTimeRuns : StackRuns 0 0xb1 := timelockRuns .lockTime

/-- OP_CHECKSEQUENCEVERIFY. -/
theorem checkSequenceRuns : StackRuns 0 0xb2 := timelockRuns .sequence

end BtcLean.Impl.ISA.X86.Interpreter
