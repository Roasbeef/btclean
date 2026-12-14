import BtcLean.Impl.ISA.RV64.ExecuteNop
import BtcLean.Impl.ISA.RV64.ExecuteNopContext

/-!
  # RV64 executeOpcode after the initial empty push

  The first push leaves the operation count at zero. Each NOP
  reads its record from the live table, increments the
  operation count and enters the dispatcher.

  Checked claims:
  * The count, depth and minimal-data checks reach dispatchOpcode
    with the OP_NOP record, nil payload and incremented count.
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

/-- The linked dispatcher receives OP_NOP and no payload after the
increment of the operation counter. -/
def NopCallAt (k : Nat) (heap : Memory) (old vm g : Word) (t : State) : Prop :=
  t.pc = btcdRV64DispatchOpcodeBase ∧ t.regs 1 = btcdRV64ExecuteOpcodeBase + 690 ∧
  t.regs 2 = opcodeBase old ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧
  t.regs 11 = record btcdRV64OpcodesBase 97 ∧ t.regs 12 = 0 ∧ t.regs 13 = 0 ∧
  t.regs 14 = 0 ∧ t.mem = nopCountedAt k heap old vm

/-- The first NOP reaches the dispatcher with operation count one. -/
def NopCall (heap : Memory) (old vm g : Word) (t : State) : Prop :=
  NopCallAt 0 heap old vm g t

/-- Starting with k operations and a checked count transition, the
opcode method passes the same record to the linked dispatcher. -/
theorem OpcodeCall.nopSingleton {buf len capacity : Word} {k : Nat} {heap : Memory}
    (counter : CountNop p k)
    (req : OpcodeCall (nopToken k heap old vm) (base old) vm (r 27) 97 t)
    (priorData : SingletonData live m old vm main ra buf len capacity heap)
    (count : readLE heap (vm + 376) 8 = word k)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) :
    CheckedArrives p t (NopCallAt k heap old vm (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, link, top, thread, ptr, opcode, nil, len, capacity, mem⟩ := req
  dsimp only at addr link top thread ptr opcode nil len capacity mem
  subst pc out
  have data := returnedFrame h
  have access := ctx.access.layout
  obtain ⟨keep, kept, counted, _⟩ :=
    nopAt_kept k free priorData.2.2.2.2.2.2.2 data.engine frame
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
  have mapped := (code.after kept).1
  have liveTable := ctx.afterTables kept
  have byte : readLE (nopInspectAt k heap old vm)
      (record btcdRV64OpcodesBase 97) 1 = 97 := by
    rw [readByte, (liveTable.2 97).1]
    rfl
  have value := recPtr.trans opcode
  obtain ⟨⟨pc, b, out⟩, trace, check, rsp, tg, v, engine, rec', pay, size, room, same⟩ :=
    nopOpcode (r := a) mapped image.2.1 (by rw [value]; exact recordAccess table 97)
      (by rw [value]; exact byte)
  dsimp only at check rsp tg v engine rec' pay size room same
  subst pc out
  obtain ⟨_, plain, _, _, _, depth, minimal, _⟩ := priorData
  have arg := rec'.trans value
  have record : DisjointRead vm 440 (b 11) 1 := by
    rw [arg]
    exact (data.engine.apart ctx.records).field (97 * 32) 1 (by decide)
  obtain ⟨⟨pc, c, out⟩, step, cond, sp', tg', vm', code', ptr', empty, cap'', same⟩ :=
    counter mapped image.2.1 (data.engine.apart image.2.2.1) data.engine.1.2.1 data.engine.2.1
      data.engine.2.2.1 (by rw [arg]; exact recordAccess table 97) record
      (by rw [arg]; exact byte) (engine.trans (receiver.trans ptr)) v
      ((nopInspectAt_read k clear (by decide) (by decide) _).trans plain.2.2.2.2)
      ((nopInspectAt_read k clear (by decide) (by decide) _).trans count)
  dsimp only at cond sp' tg' vm' code' ptr' empty cap'' same
  subst pc out
  have condition : readLE (nopCountedAt k heap old vm)
      (vm + 360) 8 = 0 := by
    simp (disch := decide) only [nopCountedAt, DisjointRead.read_field, nopInspectAt_read k clear]
    exact depth
  have flag : readLE (nopCountedAt k heap old vm)
      (vm + 312) 1 = 0 := by
    simp (disch := decide) only [nopCountedAt, DisjointRead.read_field, nopInspectAt_read k clear]
    exact minimal
  obtain ⟨u, tail, dest, back, pos, goroutine, addr, codePtr, dataPtr, zero, unused, mem⟩ :=
    active (code.after counted).1 image.2.1 data.engine.1.2.1 data.engine.2.2.1 vm' condition flag
  exact ⟨u, run.trans (trace.trans (step.trans tail)), dest, back,
    pos.trans (sp'.trans (rsp.trans stack)),
    goroutine.trans (tg'.trans (tg.trans (g.trans thread))), addr,
    codePtr.trans (code'.trans arg),
    dataPtr.trans (ptr'.trans (pay.trans (payload.trans nil))),
    zero.trans (empty.trans (size.trans (length.trans len))),
    unused.trans (cap''.trans (room.trans (cap'.trans capacity))), mem⟩

/-- With a single nil operand, the counted NOP passes its original
record to the linked dispatcher. -/
theorem OpcodeCall.nopWith {k : Nat} {heap : Memory} (counter : CountNop p k)
    (req : OpcodeCall (nopToken k heap old vm) (base old) vm (r 27) 97 t)
    (priorData : StepData live m old vm main ra heap)
    (count : readLE heap (vm + 376) 8 = word k)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) :
    CheckedArrives p t (NopCallAt k heap old vm (r 27)) :=
  OpcodeCall.nopSingleton counter req priorData count h env ctx code table free clear frame

/-- The opcode method reads the second record, increments the operation
count and passes the same record to the linked dispatcher. -/
theorem SecondOpcode.nop
    (req : SecondOpcode (beforeDrop s.mem old vm main ra) old vm (r 27) (r 10) pk 97 t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) (item : Clear old main 24) :
    CheckedArrives p t (NopCall (beforeDrop s.mem old vm main ra) old vm (r 27)) := by
  have counter : CountNop p 0 := by
    intro mem ptr regs
    exact countNop
  exact req.1.nopWith counter (repeat_data h clear item frame free ra)
    (repeat_fields h clear frame ra).2.2.2.2.1 h env ctx code table free clear frame

end BtcLean.Impl.ISA.RV64.Execute
