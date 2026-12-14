import BtcLean.Impl.ISA.RV64.ExecuteNopDispatch
import BtcLean.Impl.ISA.RV64.ExecuteNopSelect

/-!
  # Returning from RV64 OP_NOP

  The linked dispatcher saves a return PC, checks the live record
  again, and returns nil. The opcode method forwards this result
  to Step. Neither return changes the engine or operand.

  Checked claims:
  * The two linked returns resume Step with a nil error and the
    incremented operation count.
  * The saved caller words and the singleton operand survive the calls.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {op : UInt8}

/-- Step receives a nil error after OP_NOP, with the original caller
slots, a single operand and the counted operation recorded. -/
def AfterSingletonNop (k : Nat) (live : Word → Prop) (m heap : Memory)
    (old vm main ra buf len capacity g : Word) (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 214 ∧ t.regs 2 = base old ∧ t.regs 27 = g ∧
  t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.mem = afterNopAt k heap old vm ∧
  readLE t.mem (vm + 376) 8 = word (k + 1) ∧
  SingletonData live m old vm main ra buf len capacity t.mem

/-- Step receives a nil error after OP_NOP, with the original caller
slots, a single nil item and the counted operation recorded. -/
def AfterNopAt (k : Nat) (live : Word → Prop) (m heap : Memory) (old vm main ra g : Word)
    (t : State) : Prop :=
  AfterSingletonNop k live m heap old vm main ra 0 0 0 g t

/-- The first NOP returns to Step with operation count one. -/
def AfterNop (live : Word → Prop) (m heap : Memory) (old vm main ra g : Word)
    (t : State) : Prop :=
  AfterNopAt 0 live m heap old vm main ra g t

/-- A dispatcher call with the preserved stack data returns
through both epilogues and reaches Step with the updated counter. -/
theorem NopCallAt.finishSingleton {buf len capacity : Word} {k : Nat}
    (req : NopCallAt k heap old vm (r 27) t)
    (payload : SingletonData live m old vm main ra buf len capacity heap)
    (resultData : SingletonData live m old vm main ra buf len capacity
      (afterNopAt k heap old vm))
    (engine : Allocated p live old vm 440)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (frame : DispatchStack p live old vm main) :
    CheckedArrives p t
      (AfterSingletonNop k live m heap old vm main ra buf len capacity (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, link, top, thread, _, recPtr, nil, _, _, mem⟩ := req
  dsimp only at addr link top thread recPtr nil mem
  subst pc out
  obtain ⟨_, _, counted, kept⟩ := nopAt_kept k free payload.2.2.2.2.2.2.2 engine frame
  have image := dispatch.after counted
  have room := dispatchRoom (p := p) ctx.access.layout.write ctx.room
  obtain ⟨⟨pc, a, out⟩, run, load, stack, g, _, opcode, _, _, _, stored⟩ :=
    dispatchEntry image.1 image.2.1 (frame.outside _ _ dispatch.2.2.1 dispatch.2.2.2)
      frame.write frame.aligned (top.trans (dispatch_top old).symm)
      (by rw [thread]; exact ctx.access.guard)
      (by rw [thread, counted _ _ ctx.guard ctx.apart]; exact room)
  dsimp only at load stack g opcode stored
  rw [link, nil] at stored
  subst pc out
  have liveTable := ctx.afterTables kept
  have byte : readLE (afterNopAt k heap old vm) (a 11) 1 = 97 := by
    rw [opcode, recPtr, readByte, (liveTable.2 97).1]
    rfl
  have mapped := (dispatch.after kept).1
  obtain ⟨⟨pc, b, out⟩, cmp, high, rsp, tg, val, copy, same⟩ :=
    nopRange mapped image.2.1 (by rw [opcode, recPtr]; exact recordAccess table 97) byte
  dsimp only at high rsp tg val copy same
  subst pc out
  obtain ⟨⟨pc, c, out⟩, branch, target, sp', tg', val', copy', same⟩ :=
    nopTarget mapped image.2.1 val copy
  dsimp only at target sp' tg' val' copy' same
  subst pc out
  obtain ⟨⟨pc, d, out⟩, skip, retPC, sp'', tg'', same⟩ :=
    nopPlain mapped image.2.1 val' copy'
  dsimp only at retPC sp'' tg'' same
  subst pc out
  obtain ⟨saved, caller, opCount⟩ := afterNopAt_links k frame heap
  have read : DataAccess p.readable (dispatchBase old) 8 :=
    ⟨frame.aligned, by simpa using frame.read.field 0 8 (by decide)⟩
  obtain ⟨_, ⟨pc, e, out⟩, path, _, tail, dest, back, goroutine, same, noErr, zero⟩ :=
    leaveNop mapped image.2.1 (sp''.trans (sp'.trans (rsp.trans stack))) saved (by decide) read
  dsimp only at dest back goroutine same noErr zero
  subst pc out
  have access : DataAccess p.readable (opcodeBase old) 8 := by
    rw [← dispatch_top]
    exact Spend.rvSlot frame.read frame.aligned (by decide) (by decide) (by decide)
  obtain ⟨_, u, step, _, last, pc, result, finalG, memory, nil', unused⟩ :=
    leaveOpcode (code.after kept).1 code.2.1 (back.trans (dispatch_top old)) caller
      (by decide) access
  have joined := run.trans (cmp.trans (branch.trans (skip.trans (path.tail tail))))
  have threadEq := goroutine.trans (tg''.trans (tg'.trans (tg.trans (g.trans thread))))
  refine ⟨u, joined.trans (step.tail last), pc, result.trans (opcode_top old),
    finalG.trans threadEq, nil'.trans noErr, unused.trans zero, memory, ?_⟩
  rw [memory]
  exact ⟨opCount, resultData⟩

/-- With a single nil operand, Step resumes after the NOP with the
incremented count and the original stack data. -/
theorem NopCallAt.finishWith {k : Nat} (req : NopCallAt k heap old vm (r 27) t)
    (payload : StepData live m old vm main ra heap)
    (resultData : StepData live m old vm main ra (afterNopAt k heap old vm))
    (engine : Allocated p live old vm 440)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (frame : DispatchStack p live old vm main) :
    CheckedArrives p t (AfterNopAt k live m heap old vm main ra (r 27)) :=
  req.finishSingleton payload resultData engine ctx code dispatch table free frame

/-- The linked dispatcher and opcode method return nil to Step and
leave the stack and current script fields intact. -/
theorem NopCall.finish (req : NopCall heap old vm (r 27) t)
    (payload : StepData live m old vm main ra heap)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) (item : Clear old main 24) :
    CheckedArrives p t (AfterNop live m heap old vm main ra (r 27)) := by
  exact NopCallAt.finishWith (k := 0) req payload
    (payload.throughNop (returnedFrame h).engine clear item (itemEngine h) frame free)
    (returnedFrame h).engine ctx code dispatch table free frame

open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

/-- Execute runs OP_0 and OP_NOP, regaining Step with a nil error,
one nil stack item, an exhausted two-byte tokenizer, opcode index
one and operation count one. -/
theorem zeroNop (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [0, 97])
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (item : Clear old main 24)
    (size : r 11 = 2) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (fun t => AfterNop live m (beforeDrop s.mem old vm main ra) old vm main ra (r 27) t ∧
        readLE t.mem (vm + 160) 8 = 1 ∧ readLE t.mem (vm + 248) 8 = 0 ∧
        signed32 (readLE t.mem (vm + 204) 4) = 2 ∧ readLE t.mem (vm + 184) 8 = 2) := by
  obtain ⟨t, path, req⟩ := secondOpcode ret env images ctx code dispatch table stack free apart
    frame item size (by decide) (by decide) rfl ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, trace, call⟩ := req.nop success env ctx code table free clear frame item
  have data := repeat_data success clear item frame free ra
  obtain ⟨v, run, done⟩ :=
    call.finish data success ctx code dispatch table free clear frame item
  refine ⟨v, path.trans (trace.trans run), done, ?_⟩
  obtain ⟨_, _, _, _, _, memory, _⟩ := done
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, mem⟩, ⟨_, view, _, _, _, _, _, _, nil⟩, _⟩ := req
  change v.mem = afterNop (beforeDrop s.mem old vm main ra) old vm at memory
  rw [memory]
  rw [mem] at view nil
  simp (disch := decide) only [afterNop_read clear frame]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have idx := (repeat_fields success clear frame ra).2.2.2.2.2
    have field : Clear old (vm + 160) 8 := clear.field (by decide)
    obtain ⟨stack, slot⟩ := separate field
    exact (tokenStores_read slot (DisjointRead.atOffsets vm (by decide)) _ _ _ _).trans
      ((stepStores_framed _ _ _ _ _ stack).trans idx)
  · rw [BitVec.add_assoc] at nil
    exact nil
  · have cursor := view.cursor
    rw [BitVec.add_assoc] at cursor
    exact cursor
  have len := view.size
  rw [BitVec.add_assoc] at len
  exact len

end BtcLean.Impl.ISA.RV64.Execute
