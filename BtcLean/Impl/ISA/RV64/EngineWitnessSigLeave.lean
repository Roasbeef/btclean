import BtcLean.Impl.ISA.RV64.EngineWitnessSigPublication

/-!
  # RV64 CHECKSIG returns to Step with one Boolean item

  Checked claims:
  * The two enclosing handlers return nil to Step at its depth check.
  * The actual engine retains the final cursor and both counters.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {e f result : State}

variable {addr width : Word}

/-- The two linked epilogues return nil to the Step depth test
while preserving all saved links and the stack holding the result. -/
theorem SigPlaced.leaveWith {init : Nat → Word} {bits : Word} (stored : SigPlaced e f addr width)
    (orig : SigOrigin a e bits)
    (call : CheckSigCallFrom m init sig h signature key s a)
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (method : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)) :
    ∃ result, EqualReturns f result := by
  have code := dispatch.after (stored.keptWith orig call)
  have outer := method.after (stored.keptWith orig call)
  have links := stored.linksWith orig call
  obtain ⟨_, pc, sp, thread, _⟩ := id stored
  obtain ⟨d, x, first, ret, step, caller, ptr, tg, same, left, right⟩ :=
    leaveSigDispatch code.1 code.2.1 sp links.1 (by decide) ⟨by decide, readable (by decide)⟩
  rw [← pc] at first
  obtain ⟨fin, z, last, endAt, exit, resume, top, g, mem, tag, obj⟩ :=
    leaveOpcode (r := x.regs) (m := x.mem) (sp := dispatchBase old + 104)
      (same.symm ▸ outer.1) outer.2.1 ptr (same.symm ▸ links.2)
      (by decide) ⟨by decide, readable (by decide)⟩
  rw [← caller] at last
  refine ⟨z, ⟨x, ⟨d, x, first, ret, step, rfl⟩, caller, fin, z, last, endAt, exit, rfl⟩,
    resume, top, g.trans (tg.trans thread), mem.trans same, tag.trans left,
    obj.trans right, ?_⟩
  have kept := stored.higherWith orig
  rw [mem, same]
  simp (disch := decide) only [SavedCalls, kept.read]
  exact call.2.1.2.2.calls

/-- With clear flags both checked epilogues restore Step. -/
theorem SigPlaced.leave (stored : SigPlaced e f addr width) (orig : SigOrigin a e)
    (call : CheckSigCall m i sig h signature key s a)
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (method : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)) :
    ∃ result, EqualReturns f result :=
  stored.leaveWith orig call dispatch method

/-- The result is at ordinal four and cursor 25. No
instruction or argument remains in the active script. -/
theorem SigPlaced.afterWith {init : Nat → Word} {bits : Word} (stored : SigPlaced e f addr width)
    (orig : SigOrigin a e bits)
    (call : CheckSigCallFrom m init sig h signature key s a) (run : EqualReturns f result)
    (env : Setup permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 25 25 1 4 4 result := by
  obtain ⟨_, pc, top, g, mem, tag, value, calls⟩ := run
  obtain ⟨_, _, _, _, nil, obj, _⟩ := id stored
  have kept := stored.higherWith orig
  have head := (stored.fieldsWith orig).1
  have retained := stored.keptWith orig call
  rw [← mem] at kept head retained
  have current := call.2.1.2.2
  have prior := current.input
  refine ⟨pc, top, g, tag.trans nil, value.trans obj, ?_, calls, head,
    ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside retained,
      ?_, ?_, (env.after retained).disabled⟩, ?_, ?_, ?_, retained⟩
  · simp (disch := decide) only [PushFields, kept.read]
    exact current.fields
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.view.basePtr
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.view.size
  · rw [kept.read _ _ (by decide) (by decide) (by decide)]
    exact prior.view.cursor
  · exact fun j hj => (retained.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.capacity
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.clear
  · rw [kept.read _ _ (by decide) (by decide) (by decide)]
    exact current.current
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans current.opcode
  exact (kept.read _ _ (by decide) (by decide) (by decide)).trans current.charged

/-- With clear flags Step sees the final locking cursor. -/
theorem SigPlaced.after (stored : SigPlaced e f addr width) (orig : SigOrigin a e)
    (call : CheckSigCall m i sig h signature key s a) (run : EqualReturns f result)
    (env : Setup permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 25 25 1 4 4 result :=
  stored.afterWith orig call run env image ctx

/-- The two linked epilogues return nil to the Step depth test
while preserving all saved links and the stack holding false. -/
theorem SigStored.leave (stored : SigStored e f) (orig : SigOrigin a e)
    (call : CheckSigCall m i sig h signature key s a)
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (method : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)) :
    ∃ result, EqualReturns f result := by
  exact SigPlaced.leave (addr := 0) (width := 0) stored orig call dispatch method

/-- The false result is at ordinal four and cursor 25. No
instruction or argument remains in the active script. -/
theorem SigStored.after (stored : SigStored e f) (orig : SigOrigin a e)
    (call : CheckSigCall m i sig h signature key s a) (run : EqualReturns f result)
    (env : Setup permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript h) 25 25 1 4 4 result := by
  exact SigPlaced.after (addr := 0) (width := 0) stored orig call run env image ctx

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
