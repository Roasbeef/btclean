import BtcLean.Impl.ISA.X86.ExecuteContext

/-!
  # The first x86-64 dispatchOpcode call

  The method checks the initial opcode against the original live
  record and the context produced by the constructor. The zero and
  positive constants follow the same path to the dispatcher.

  Checked claims:
  * An initial width-one opcode at most OP_16 reaches dispatchOpcode.
  * The dispatcher receives the original engine, selected opcode record
    and empty payload, with the return link on the stack.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s t : State} {f : Flags} {pk : List UInt8}
  {respond : State → Option State} {op : UInt8}

/-- The dispatcher receives the engine, record and nil payload from
Step, with the linked return address at the new stack pointer. -/
def DispatchCall (heap : Memory) (sp fs vm bp ra g : Word) (op : UInt8) (t : State) : Prop :=
  t.pc = btcdAMD64DispatchOpcodeBase ∧ t.regs 4 = sp + 40 ∧ t.regs 5 = sp + 112 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = vm ∧ t.regs 3 = record btcdAMD64OpcodesBase op ∧
  t.regs 1 = 0 ∧ t.regs 7 = 0 ∧ t.regs 6 = 0 ∧ t.mem = dispatchMemory heap sp vm bp ra op

/-- The linked method reloads the byte from the live record after
its prologue and dispatches the initial small opcode. -/
theorem AtOpcode.dispatch (req : AtOpcode s.mem (child old) fs vm (r 5) ra (r 14) op t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : Loaded live old m btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode
      (UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size))
    (table : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440) (small : op.toNat ≤ 96) :
    CheckedArrives p t (DispatchCall s.mem (child old) fs vm (r 5) ra (r 14) op) := by
  obtain ⟨pc, rs, fl, out, tls⟩ := t
  obtain ⟨⟨addr, top, base, thread, seg, lo, hi, ptr, opcode, nil, len, capacity, mem⟩, _⟩ := req
  dsimp only at addr top base thread seg lo hi ptr opcode nil len capacity mem
  subst pc out tls
  have data := returnedFrame h
  have keep := opcodeMemory_kept free data.kept data.engine (r 5) ra op
  have image := code.after keep
  have safe := separate (free _ _ code.2.2.1 code.2.2.2)
  have write : UserSpan p.writable (child old) 440 := region ctx.access.layout.write env.write
  obtain ⟨initial, ⟨pc, a, flags, out, tls⟩, run, load, stack, frame, g, segment, l, u,
    receiver, recPtr, payload, length, cap', saved⟩ :=
    opcodeEntry (f := fl) (fs := fs) image.1 image.2.1 safe write top
      (by rw [thread]; exact ctx.access.guard) (by
        rw [thread, keep _ _ ctx.guard ctx.apart]
        exact enough write ctx.room (by decide))
  dsimp only at load stack frame g segment l u receiver recPtr payload length cap' saved
  rw [base, nil] at saved
  subst pc out tls
  have kept := checkMemory_kept free data.kept data.engine (r 5) ra op
  have mapped := (code.after kept).1
  have liveTable := ctx.afterTables kept
  have byte : readLE (checkMemory s.mem (child old) vm (r 5) ra op)
      (record btcdAMD64OpcodesBase op) 1 = op.toBitVec.zeroExtend 64 := by
    rw [readByte, (liveTable.2 op).1]
  have value := recPtr.trans opcode
  obtain ⟨context, depth, minimal⟩ := dispatchContext h clear ra op
  obtain ⟨_, v, trace, check, rsp, bp, tg, seg', l', u', engine, rec', pay, size, room, mem⟩ :=
    smallOpcode (r := a) (f := flags) (fs := fs) mapped image.2.1
      (by rw [value]; exact recordAccess table op) (by rw [value]; exact byte) small
      data.engine.1.2.1 context depth minimal (receiver.trans ptr) (length.trans len) stack write
  exact ⟨initial, v, run.trans trace, check, rsp, bp.trans frame, tg.trans (g.trans thread),
    seg', l'.trans (l.trans lo), u'.trans (u.trans hi), engine, rec'.trans value,
    pay.trans (payload.trans nil), size.trans (length.trans len), room.trans (cap'.trans capacity),
    mem⟩

/-- From public Execute entry, an empty unlocking script and a
nonempty width-one locking script beginning with a byte at most OP_16
reach the linked dispatcher with that byte's original record. -/
theorem firstDispatch (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : Loaded live old m btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode
      (UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size))
    (table : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32))
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (size : r 3 = word pk.length) (pos : 0 < pk.length) (limit : pk.length ≤ 10000)
    (small : pk[0].toNat ≤ 96) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (DispatchCall s.mem (child old) fs vm (r 5) ra (r 14) pk[0]) := by
  obtain ⟨initial, t, run, req⟩ := firstOpcode ret env images ctx stack free apart size pos limit ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, tail, result⟩ := req.dispatch success env ctx code table free clear small
  exact ⟨initial, u, run.trans tail, result⟩

end BtcLean.Impl.ISA.X86.Execute
