import BtcLean.Impl.ISA.RV64.ExecuteContext

/-!
  # Linked RV64 dispatch of a small initial opcode

  The selected opcode comes from the locking script and the live
  metadata record. The script width gives an empty payload. The
  constructor and frame facts supply the initial engine checks.

  Checked claims:
  * The opcode prologue saves its return link and empty payload pointer.
  * For an initial width-one byte through OP_16 the call from Execute
    reaches the dispatcher with the selected record and empty payload.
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

/-- The dispatcher receives the same engine pointer, opcode record
and empty data slice as the preceding opcode call. -/
def DispatchCall (heap : Memory) (old vm ra g : Word) (op : UInt8) (t : State) : Prop :=
  t.pc = btcdRV64DispatchOpcodeBase ∧ t.regs 1 = btcdRV64ExecuteOpcodeBase + 690 ∧
  t.regs 2 = opcodeBase old ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧
  t.regs 11 = record btcdRV64OpcodesBase op ∧ t.regs 12 = 0 ∧ t.regs 13 = 0 ∧
  t.regs 14 = 0 ∧ t.mem = dispatchMemory heap old vm ra op

/-- The linked opcode method reads the live opcode record twice and
passes the small first opcode to the dispatcher. -/
theorem AtOpcode.dispatch (req : AtOpcode s.mem (base old) vm ra (r 27) op t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440) (small : op.toNat ≤ 96) :
    CheckedArrives p t (DispatchCall s.mem old vm ra (r 27) op) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨⟨addr, link, top, thread, ptr, opcode, nil, len, capacity, mem⟩, _⟩ := req
  dsimp only at addr link top thread ptr opcode nil len capacity mem
  subst pc out
  have data := returnedFrame h
  have access := ctx.access.layout
  have keep := opcodeMemory_kept free data.kept data.engine ra op
  have image := code.after keep
  have safe := (free _ _ code.2.2.1 code.2.2.2).2.1.storeField 56 104 (by decide)
  have write : Span p.writable (opcodeBase old) 104 := access.write.field 56 104 (by decide)
  have align : (opcodeBase old).toNat % 8 = 0 :=
    (Spend.rvSlot (n := 8) access.write access.aligned (by decide) (by decide) (by decide)).1
  obtain ⟨⟨pc, a, out⟩, run, load, stack, g, receiver, recPtr, payload, length,
    cap', saved⟩ :=
    opcodeEntry (sp := opcodeBase old) image.1 image.2.1 safe write align
      (top.trans (opcode_top old).symm)
      (by rw [thread]; exact ctx.access.guard) (by
        rw [thread, keep _ _ ctx.guard ctx.apart, opcode_top]
        exact (enough access.write env.write ctx.room).2.2)
  dsimp only at load stack g receiver recPtr payload length cap' saved
  rw [link, nil] at saved
  subst pc out
  have kept := dispatchMemory_kept free data.kept data.engine ra op
  have mapped := (code.after kept).1
  have liveTable := ctx.afterTables kept
  have byte : readLE (dispatchMemory s.mem old vm ra op) (record btcdRV64OpcodesBase op) 1 =
      op.toBitVec.zeroExtend 64 := by
    rw [readByte, (liveTable.2 op).1]
  have bound : (op.toBitVec.zeroExtend 64).toNat ≤ 96 := by
    simpa using small
  have value := recPtr.trans opcode
  obtain ⟨⟨pc, b, out⟩, trace, check, rsp, tg, v, engine, rec', pay, size, room, same⟩ :=
    smallOpcode (r := a) mapped image.2.1 (by rw [value]; exact recordAccess table op)
      (by rw [value]; exact byte) bound
  dsimp only at check rsp tg v engine rec' pay size room same
  subst pc out
  obtain ⟨context, depth, minimal⟩ := dispatchContext h clear ra op
  have arg := rec'.trans value
  obtain ⟨⟨pc, c, out⟩, step, cond, sp', tg', vm', code', ptr', empty, cap'', same⟩ :=
    smallElement mapped image.2.1 data.engine.1.2.1 data.engine.2.2.1
      (by rw [arg]; exact recordAccess table op) (by rw [arg]; exact byte)
      (engine.trans (receiver.trans ptr)) (size.trans (length.trans len)) v bound context
  dsimp only at cond sp' tg' vm' code' ptr' empty cap'' same
  subst pc out
  obtain ⟨u, tail, dest, back, pos, goroutine, addr, codePtr, dataPtr, zero, unused, mem⟩ :=
    active mapped image.2.1 data.engine.1.2.1 data.engine.2.2.1 vm' depth minimal
  exact ⟨u, run.trans (trace.trans (step.trans tail)), dest, back,
    pos.trans (sp'.trans (rsp.trans stack)),
    goroutine.trans (tg'.trans (tg.trans (g.trans thread))), addr,
    codePtr.trans (code'.trans arg),
    dataPtr.trans (ptr'.trans (pay.trans (payload.trans nil))),
    zero.trans empty, unused.trans (cap''.trans (room.trans (cap'.trans capacity))), mem⟩

/-- The invocation of the public Execute method on the returned engine
reaches the dispatcher on an initial opcode through OP_16 when the
unlocking script is empty and the locking script consists of bounded
width-one opcodes. -/
theorem firstDispatch (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (size : r 11 = word pk.length) (pos : 0 < pk.length) (limit : pk.length ≤ 10000)
    (small : pk[0].toNat ≤ 96) (ra : Word) :
    CheckedArrives p (invoke s ra) (DispatchCall s.mem old vm ra (r 27) pk[0]) := by
  obtain ⟨t, run, req⟩ := firstOpcode ret env images ctx stack free apart size pos limit ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, tail, result⟩ := req.dispatch success env ctx code table free clear small
  exact ⟨u, run.trans tail, result⟩

end BtcLean.Impl.ISA.RV64.Execute
