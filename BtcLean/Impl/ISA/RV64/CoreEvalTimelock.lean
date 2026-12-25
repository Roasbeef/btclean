import BtcLean.Impl.ISA.RV64.CoreEvalHelperNumberCall
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalTimelockSpend

/-!
  # CHECKLOCKTIMEVERIFY and CHECKSEQUENCEVERIFY on RV64

  Both opcodes leave the stack unchanged. Core reads the top element as a
  number of at most five bytes and asks the signature checker.

  Checked claims:
  * `checkLockTimeRuns`, `checkSequenceRuns`: the handler has the result of
    the reference on every stack that passed the size check. It makes no
    request for storage.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Opcode ScriptError ScriptNum.read SpendContext)
open BtcLean.Script.ScriptNum (abs_lt_of_read_eq_some)
open CoreSha (saved)
open CoreSpend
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
    c.enabled (X86.Eval.Consensus.argument flags) = c.on flags := by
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
  {base start m : Memory} {cell old out table tx cache back : Word} {E : EvalCall}
  {g : Nat → Word} {mine os : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {version : Script.SigVersion} {v : Int} {c : Timelock}

/-- The entries of the checker's method table lead to its methods. -/
private theorem methodEntry (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (work : HeapWork H S base m mine k) (c : Timelock) :
    DataAccess p.readable (table + c.place) 8 ∧ readLE m (table + c.place) 8 = c.base := by
  have entries := spend.timelocks
  cases c
  · refine ⟨entries.lockTimeRead, (work.read (a := table + 16#64) (n := 8) ?_ ?_).trans
      entries.lockTime⟩
    · simpa using entries.own.field 0 8 (by decide)
    · simpa using entries.away.reads.field 0 8 (show 0 + 8 ≤ 16 by decide)
  · have at_ : table + 16#64 + BitVec.ofNat 64 8 = table + 24#64 := by
      rw [BitVec.add_assoc]
      rfl
    have own := entries.own.field 8 8 (by decide)
    have away := entries.away.reads.field 8 8 (show 8 + 8 ≤ 16 by decide)
    rw [at_] at own away
    exact ⟨entries.sequenceRead, (work.read own away).trans entries.sequence⟩

/-- A call of the method answers as the reference and keeps the state of the
interpreter. -/
private theorem methodCall (code : TimelockCode p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (call : Calling E.sp g m c.base back u) (even : back.toNat % 2 = 0)
    (x10 : u.regs 10 = E.checker) (x11 : u.regs 11 = E.sp + c.slot)
    (number : readLE u.mem (E.sp + c.slot) 8 = BitVec.ofInt 64 v) (pos : 0 ≤ v)
    (high : v < 2 ^ 63)
    (next : ∀ w, CallSite E.sp g back w → w.regs 10 = (if c.check ctx v then 1#64 else 0#64) →
      Stage H S base start E mine k w.mem n old room last out cap rows [] → Served p lib post w) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  obtain ⟨input, found⟩ : ∃ input, ctx.input = some input :=
    ⟨_, List.getElem?_eq_getElem spend.spend.valid⟩
  have numRead : DataAccess p.readable (E.sp + c.slot) 8 := by
    cases c <;> exact room'.load _ 8 (by decide) (by decide)
  obtain ⟨reads, one, two, three⟩ := timelockReads fixed spend h.work found numRead number pos high
  have callApart : ∀ z ∈ timelockSlots, SlotsApart z (c.slot, 8) := by cases c <;> decide
  have four : Clear (spots E.sp timelockSlots) (E.sp + c.slot) 8 :=
    Clear.apart (r := (E.sp + c.slot, 8)) (List.forall_mem_map.mpr
      fun z mem => (callApart z mem).spots)
  have code' := code.work fixed.ses h.work
  have seen := fixed.frame.seen fixed.ses h.work
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, mem, link, top, kept⟩ := call
  dsimp only at *
  obtain ⟨w, walk, pcW, keptW, keep, answer⟩ := c.body code' room' seen top link even x10 x11 reads
    one two three four
  rw [← c.check_eq found] at answer
  exact .code walk (next w ⟨pcW, (keptW 2 (by simp)).trans top, fun j mem =>
    (keptW j (List.mem_cons_of_mem _ mem)).trans (kept j mem)⟩ answer
      (h.changes fixed keep (by decide) (by decide)))

/-- The handler after the call that reads the number. -/
private theorem timelockAsk (code : TimelockCode p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (site : EvalSite E (evalEntry + BitVec.ofNat 64 c.read) u) (r8 : u.regs 8 = E.sp + c.slot)
    (number : readLE u.mem (E.sp + c.slot) 8 = BitVec.ofInt 64 v)
    (low : -2 ^ 63 ≤ v) (high : v < 2 ^ 63)
    (negative : v < 0 → Failing p H lib post S base start E mine k 20)
    (good : 0 ≤ v → (c.ignored v || c.check ctx v) = true →
      Going p H lib post S base start E mine k n (stackItems rows))
    (bad : 0 ≤ v → (c.ignored v || c.check ctx v) = false →
      Failing p H lib post S base start E mine k 21) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have write := err_write fixed
  have object := spend.spend.object
  have signed : (BitVec.ofInt 64 v).toInt = v := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have tableAt : readLE u.mem E.checker 8 = table := by
    simpa using (object.field h.work 0 8 (by decide)).trans (by simpa using object.method)
  have entry := methodEntry spend h.work c
  obtain ⟨t, path, state⟩ := timelockMethod (c := c) (v := v) linked room' site.hold h.cells r8
    number signed (first_access object.read object.even 8 (by decide) (by decide)) tableAt entry.1
    entry.2 fixed.errSome write
  rw [← site.pc] at path
  refine .code path ?_
  by_cases neg : v < 0
  · rw [ite_eq_left neg] at state
    exact Failing.next (j := 0) (negative neg) fixed h site.hold state (by decide)
  rw [ite_eq_right neg] at state
  by_cases ign : c.ignored v = true
  · rw [ite_eq_left ign] at state
    exact good (by omega) (by rw [ign]; rfl) t _ _ _ _ _ _ state.1 rfl (state.2.symm ▸ h)
  rw [ite_eq_right ign] at state
  obtain ⟨call, hold, x10, x11⟩ := state
  refine methodCall code fixed spend (call.mem.symm ▸ h) call (by cases c <;> decide) x10 x11
    (call.mem.symm ▸ number) (by omega) high fun w back answer whole => ?_
  obtain ⟨z, last_, final⟩ := timelockEnd (c := c) (fixed.linked.work fixed.ses whole.work) room'
    (hold.back back) whole.cells answer fixed.errSome write
  rw [← back.pc] at last_
  refine .code last_ ?_
  rw [Bool.not_eq_true] at ign
  cases result : c.check ctx v
  · rw [result, ite_eq_right Bool.false_ne_true] at final
    exact Failing.next (j := 0) (bad (by omega) (by rw [ign, result]; rfl)) fixed whole
      (hold.back back) final (by decide)
  · rw [result, ite_eq_left rfl] at final
    exact good (by omega) (by rw [ign, result]; rfl) z _ _ _ _ _ _ final.1 rfl
      (final.2.symm ▸ whole)

/-- The handler of a timelock opcode has the result of the reference. -/
theorem timelockRuns (c : Timelock) : StackRuns 0 c.byte := by
  intro p H lib S base start cell E table tx cache ctx d encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have h := at_.stage
  have fixed := around.fixed
  have place : target c.byte = evalEntry + BitVec.ofNat 64 c.entry := by cases c <;> decide
  have site : EvalSite E (evalEntry + BitVec.ofNat 64 c.entry) u := place ▸ at_.site
  rw [c.execute_eq d ctx data next s around.checker] at numbers done
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have write := err_write fixed
  have flag : c.enabled E.flags = c.on d.flags := by
    rw [around.spend.flagsArg, c.enabled_argument]
  have few := at_.few
  unfold Timelock.rule at numbers done
  cases on : c.on d.flags
  · simp only [on, Bool.not_false, ↓reduceIte] at done
    obtain ⟨t, path, siteT, r25, r26, r20, r12, same⟩ := timelockSkip linked room' site.hold
      h.cells readVec fixed.vecEven h.stack.first h.stack.last (by omega) (flag.trans on)
      (fixed.third.now h.work) fixed.third.read
    rw [← site.pc] at path
    exact .code path (done t old room data out cap rows siteT r25 r26 r20 r12 at_.items
      (same.symm ▸ h))
  simp only [on, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← at_.items] at numbers done
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · obtain ⟨t, path, failed⟩ := timelockNothing linked room' site.hold h.cells readVec
      fixed.vecEven h.stack.first (h.stack.last.trans (by simp)) (flag.trans on) fixed.errSome
      write
    rw [← site.pc] at path
    exact .code path (Failing.next (j := 0) done fixed h site.hold failed (by decide))
  rw [stackItems_snoc] at numbers done
  simp only [List.length_append, List.length_singleton] at few
  cases number : ScriptNum.read false 5 row.bytes with
  | none => exact absurd (by simp only [number]) numbers
  | some v =>
    simp only [number] at done
    have bound := abs_lt.mp (abs_lt_of_read_eq_some number)
    norm_num at bound
    obtain ⟨t, path, pc, same, link, hold, regs, x10, x11, x12, x13⟩ := timelockNumber
      (count := front.length) linked room' site.hold h.cells readVec fixed.vecEven h.stack.first
      (by simpa using h.stack.last) (by omega) (flag.trans on)
    rw [← site.pc] at path
    refine .code path ?_
    refine Stage.numberCall (i := front.length) (vals := [(8, E.sp + c.slot)])
      around.services.helpers fixed (same.symm ▸ h) pc link (by cases c <;> decide)
      (by cases c <;> decide) (by cases c <;> decide) (by cases c <;> decide) x10 (by simp) x11 x12
      x13 (by decide) hold regs (by simp [saved]) (by simpa using number)
      fun w pcW holdW regsW value _ stage => ?_
    refine timelockAsk around.services.timelocks fixed around.spend stage ⟨pcW, holdW⟩
      (regsW _ (List.mem_singleton_self _)) value (by omega) (by omega)
      (fun neg => ?_) (fun pos ok => ?_) fun pos fail => ?_
    · rwa [ite_eq_left neg] at done
    · rw [ite_eq_right (by omega)] at done
      have goal : Checking p H lib post S base start E mine k s.opCount s.stack := by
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

end BtcLean.Impl.ISA.RV64.CoreEval
