import BtcLean.Impl.ISA.RV64.ExecuteReadPayload
import BtcLean.Impl.ISA.RV64.ExecuteContext

/-!
  # RV64 executeOpcode forwards the tokenizer's data slice

  A direct or prefixed push has an opcode between 1 and 78, and the
  opcodes up to 96 take the same path. It skips the operation count
  increment and instead checks the signed length against 520. A zero-length PUSHDATA need not have a nil
  pointer, so all three words of the data slice matter.

  Checked claims:
  * In an active branch with MINIMALDATA off and no Taproot context,
    a bounded push enters dispatchOpcode with the original data slice.
  * The engine, opcode record and each payload byte survive the two
    prologue stores to the link and argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

/-- The dispatch call preserves the opcode method's arguments, the
selected record byte, and the entire payload. The only writes are the
two spills identified by opcodeStores. -/
def PushDispatch (m : Memory) (bp vm g data : Word) (pos cap : Nat)
    (token : Script.Token) (t : State) : Prop :=
  t.pc = btcdRV64DispatchOpcodeBase ∧ t.regs 1 = btcdRV64ExecuteOpcodeBase + 690 ∧
  t.regs 2 = bp ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧
  t.regs 11 = record btcdRV64OpcodesBase token.opcode ∧
  t.regs 12 = sliceBase data pos cap token.opcode ∧ t.regs 13 = word token.data.length ∧
  t.regs 14 = sliceCapacity pos cap token.opcode ∧
  t.mem = opcodeStores m bp (btcdRV64EngineStepBase + 214) (t.regs 12) ∧
  readLE t.mem (t.regs 11) 1 = token.opcode.toBitVec.zeroExtend 64 ∧
  ∀ i (hi : i < token.data.length), t.mem (t.regs 12 + word i) = token.data[i].toBitVec

/-- An uncounted opcode in the active legacy context reaches the
dispatcher with the exact three words passed by Step. -/
theorem ReadCall.dispatch (req : ReadCall heap sp vm g data pos cap token s)
    (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode heap)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (safe : DisjointRead bp 104 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (write : Span p.writable bp 104) (align : bp.toNat % 8 = 0)
    (top : bp + 72 = sp) (guard : DataAccess p.readable (g + 16) 8)
    (room : (readLE heap (g + 16) 8).toNat < sp.toNat)
    (read : Span p.readable vm 440) (aligned : vm.toNat % 8 = 0)
    (clear : DisjointRead bp 104 vm 440)
    (lookup : DataAccess p.readable (record btcdRV64OpcodesBase token.opcode) 1)
    (table : DisjointRead bp 104 (record btcdRV64OpcodesBase token.opcode) 1)
    (byte : readLE heap (record btcdRV64OpcodesBase token.opcode) 1 =
      token.opcode.toBitVec.zeroExtend 64)
    (outside : DisjointRead bp 104 (sliceBase data pos cap token.opcode) token.data.length)
    (context : readLE heap (vm + 424) 8 = 0) (depth : readLE heap (vm + 360) 8 = 0)
    (minimal : readLE heap (vm + 312) 1 = 0)
    (small : token.opcode.toNat ≤ 96) (limit : token.data.length ≤ 520) :
    CheckedArrives p s (PushDispatch heap bp vm g data pos cap token) := by
  obtain ⟨pc, rs, out⟩ := s
  obtain ⟨addr, link, stack, thread, ptr, opcode, payload, len, capacity, mem, contents⟩ := req
  dsimp only at addr link stack thread ptr opcode payload len capacity mem contents
  subst pc out
  obtain ⟨⟨pc, a, out⟩, run, load, rsp, tg, receiver, recPtr, raw, length, size, saved⟩ :=
    opcodeEntry mapped ex safe write align (stack.trans top.symm)
      (by rw [thread]; exact guard) (by rw [thread, top]; exact room)
  dsimp only at load rsp tg receiver recPtr raw length size saved
  rw [link, payload] at saved
  subst pc out
  have framed := opcodeStores_framed heap bp (btcdRV64EngineStepBase + 214)
    (sliceBase data pos cap token.opcode)
  have image := framed.mapped safe mapped
  have value := (framed _ _ table).trans byte
  have small' : (token.opcode.toBitVec.zeroExtend 64).toNat ≤ 96 := by
    simpa using small
  have recArg := recPtr.trans opcode
  obtain ⟨⟨pc, b, out⟩, trace, check, pos', g', v, engine, rec', pay, n, room', same⟩ :=
    smallOpcode (r := a) image ex (by rw [recArg]; exact lookup)
      (by rw [recArg]; exact value) small'
  dsimp only at check pos' g' v engine rec' pay n room' same
  subst pc out
  have arg := rec'.trans recArg
  have bounded : (b 13).toInt ≤ 520 := by
    rw [n, length, len, word_signed (by omega)]
    omega
  obtain ⟨⟨pc, c, out⟩, step, cond, sp', tg', vm', code', ptr', count', cap', same⟩ :=
    boundedElement image ex read aligned (by rw [arg]; exact lookup) (by rw [arg]; exact value)
      (engine.trans (receiver.trans ptr)) bounded v small'
      ((framed _ _ (clear.field 424 8 (by decide))).trans context)
  dsimp only at cond sp' tg' vm' code' ptr' count' cap' same
  subst pc out
  obtain ⟨u, tail, dest, back, atSp, goroutine, address, codePtr, dataPtr, size', unused, mem⟩ :=
    active image ex read aligned vm'
      ((framed _ _ (clear.field 360 8 (by decide))).trans depth)
      ((framed _ _ (clear.field 312 1 (by decide))).trans minimal)
  have slice := dataPtr.trans (ptr'.trans (pay.trans raw))
  have recordPtr := codePtr.trans (code'.trans arg)
  refine ⟨u, run.trans (trace.trans (step.trans tail)), dest, back,
    atSp.trans (sp'.trans (pos'.trans rsp)),
    goroutine.trans (tg'.trans (g'.trans (tg.trans thread))), address, recordPtr,
    slice.trans payload, size'.trans (count'.trans (n.trans (length.trans len))),
    unused.trans (cap'.trans (room'.trans (size.trans capacity))), ?_, ?_, ?_⟩
  · rw [mem, slice, payload]
  · rw [mem, recordPtr]
    exact value
  intro i hi
  rw [mem, slice, payload, framed.byte outside hi, ← payload]
  exact contents i hi

end BtcLean.Impl.ISA.RV64.Execute
