import BtcLean.Impl.ISA.RV64.ExecuteDupDispatch
import BtcLean.Impl.ISA.RV64.ExecuteNop
import BtcLean.Impl.ISA.RV64.ExecuteHashCheck

/-!
  # RV64 dispatch of a counted stack operation

  The record byte is checked twice, once before the counter store
  and once before the code separator test.

  Checked claims:
  * Eligible opcodes in the ranges 97 through 125, 135 through 140 and 154 through 255 reach
    dispatchOpcode with the counter incremented and the original arguments intact.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

variable {bp : Word} {cap : Nat}

/-- The dispatcher receives the original record and slice registers
with the two opcode frame stores and one engine count store visible. -/
def CountedDispatch (m : Memory) (bp vm g data : Word) (pos cap count : Nat)
    (token : Script.Token) (t : State) : Prop :=
  t.pc = btcdRV64DispatchOpcodeBase ∧ t.regs 1 = btcdRV64ExecuteOpcodeBase + 690 ∧
  t.regs 2 = bp ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧
  t.regs 11 = record btcdRV64OpcodesBase token.opcode ∧
  t.regs 12 = sliceBase data pos cap token.opcode ∧ t.regs 13 = word token.data.length ∧
  t.regs 14 = sliceCapacity pos cap token.opcode ∧
  t.mem = storeLE 8 (opcodeStores m bp (btcdRV64EngineStepBase + 214) (t.regs 12))
    (vm + 376) (word (count + 1)) ∧
  readLE t.mem (t.regs 11) 1 = token.opcode.toBitVec.zeroExtend 64

/-- Each supported range reaches the same charged dispatch point,
including the enabled bytes between the disabled groups. -/
theorem ReadCall.countedPassing (req : ReadCall heap sp vm g data pos cap token s)
    (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode heap)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (safe : DisjointRead bp 104 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (write : Span p.writable bp 104) (align : bp.toNat % 8 = 0)
    (top : bp + 72 = sp) (guard : DataAccess p.readable (g + 16) 8)
    (room : (readLE heap (g + 16) 8).toNat < sp.toNat)
    (read : Span p.readable vm 440) (update : Span p.writable vm 440)
    (aligned : vm.toNat % 8 = 0)
    (clear : DisjointRead bp 104 vm 440)
    (lookup : DataAccess p.readable (record btcdRV64OpcodesBase token.opcode) 1)
    (table : DisjointRead bp 104 (record btcdRV64OpcodesBase token.opcode) 1)
    (byte : readLE heap (record btcdRV64OpcodesBase token.opcode) 1 =
      token.opcode.toBitVec.zeroExtend 64)
    (apart : DisjointRead vm 440 (record btcdRV64OpcodesBase token.opcode) 1)
    (context : readLE heap (vm + 424) 8 = 0) (depth : readLE heap (vm + 360) 8 = 0)
    (minimal : readLE heap (vm + 312) 1 = 0)
    (current : readLE heap (vm + 376) 8 = word count) (bound : count < 201)
    (lo : 96 < token.opcode.toNat)
    (range : (token.opcode.toNat ≤ 125 ∨ 154 ≤ token.opcode.toNat) ∨
      135 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 140)
    (legal : token.opcode.toNat ≠ 101 ∧ token.opcode.toNat ≠ 102)
    (plain : token.opcode.toNat ≠ 171) :
    CheckedArrives p s (CountedDispatch heap bp vm g data pos cap count token) := by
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
  have lower : 96 < (token.opcode.toBitVec.zeroExtend 64).toNat := by simpa using lo
  have diff (v : Word) (h : token.opcode.toNat ≠ v.toNat) :
      v ≠ token.opcode.toBitVec.zeroExtend 64 := by
    intro eq
    exact h (by rw [eq]; simp)
  have recArg := recPtr.trans opcode
  obtain ⟨⟨pc, b, out⟩, trace, check, pos', g', v, engine, rec', pay, n, room', same⟩ :=
    (match range with
    | .inl (.inl hi) => eligibleOpcode (r := a) image ex (by rw [recArg]; exact lookup)
        (by rw [recArg]; exact value) (by simpa using hi) (diff _ legal.1) (diff _ legal.2)
    | .inl (.inr hi) => upperOpcode (r := a) image ex (by rw [recArg]; exact lookup)
        (by rw [recArg]; exact value) (by simpa using hi)
    | .inr mid => middleOpcode (r := a) image ex (by rw [recArg]; exact lookup)
        (by rw [recArg]; exact value) (by simpa using mid.1) (by simpa using mid.2))
  dsimp only at check pos' g' v engine rec' pay n room' same
  subst pc out
  have arg := rec'.trans recArg
  obtain ⟨⟨pc, c, out⟩, step, cond, sp', tg', vm', code', ptr', count', cap', same⟩ :=
    chargeAt (r := b) bound lower (diff _ plain)
      image ex (pushCodeApart update ex) read update aligned (by rw [arg]; exact lookup)
      (by rw [arg]; exact apart) (by rw [arg]; exact value) (engine.trans (receiver.trans ptr)) v
      ((framed _ _ (clear.field 424 8 (by decide))).trans context)
      ((framed _ _ (clear.field 376 8 (by decide))).trans current)
  dsimp only at cond sp' tg' vm' code' ptr' count' cap' same
  subst pc out
  obtain ⟨u, tail, dest, back, atSp, goroutine, address, codePtr, dataPtr, size', unused, mem⟩ :=
    active (image.afterStore 8 (word (count + 1))
      ((pushCodeApart update ex).storeField 376 8 (by decide))) ex read aligned vm'
      (by
        simp (disch := decide) only [DisjointRead.read_field]
        exact (framed _ _ (clear.field 360 8 (by decide))).trans depth)
      (by
        simp (disch := decide) only [DisjointRead.read_field]
        exact (framed _ _ (clear.field 312 1 (by decide))).trans minimal)
  have slice := dataPtr.trans (ptr'.trans (pay.trans raw))
  have recordPtr := codePtr.trans (code'.trans arg)
  refine ⟨u, run.trans (trace.trans (step.trans tail)), dest, back,
    atSp.trans (sp'.trans (pos'.trans rsp)),
    goroutine.trans (tg'.trans (g'.trans (tg.trans thread))), address, recordPtr,
    slice.trans payload, size'.trans (count'.trans (n.trans (length.trans len))),
    unused.trans (cap'.trans (room'.trans (size.trans capacity))), ?_, ?_⟩
  · rw [slice, payload]
    exact mem
  rw [mem, recordPtr]
  exact ((apart.storeField 376 8 (by decide)).read_store _ _).trans value

/-- In an active, plain context the linked method charges an eligible
opcode up to OP_TUCK or above OP_RSHIFT, except OP_CODESEPARATOR. -/
theorem ReadCall.countedInRange (req : ReadCall heap sp vm g data pos cap token s)
    (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode heap)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (safe : DisjointRead bp 104 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (write : Span p.writable bp 104) (align : bp.toNat % 8 = 0)
    (top : bp + 72 = sp) (guard : DataAccess p.readable (g + 16) 8)
    (room : (readLE heap (g + 16) 8).toNat < sp.toNat)
    (read : Span p.readable vm 440) (update : Span p.writable vm 440)
    (aligned : vm.toNat % 8 = 0)
    (clear : DisjointRead bp 104 vm 440)
    (lookup : DataAccess p.readable (record btcdRV64OpcodesBase token.opcode) 1)
    (table : DisjointRead bp 104 (record btcdRV64OpcodesBase token.opcode) 1)
    (byte : readLE heap (record btcdRV64OpcodesBase token.opcode) 1 =
      token.opcode.toBitVec.zeroExtend 64)
    (apart : DisjointRead vm 440 (record btcdRV64OpcodesBase token.opcode) 1)
    (context : readLE heap (vm + 424) 8 = 0) (depth : readLE heap (vm + 360) 8 = 0)
    (minimal : readLE heap (vm + 312) 1 = 0)
    (current : readLE heap (vm + 376) 8 = word count) (bound : count < 201)
    (lo : 96 < token.opcode.toNat) (range : token.opcode.toNat ≤ 125 ∨ 154 ≤ token.opcode.toNat)
    (legal : token.opcode.toNat ≠ 101 ∧ token.opcode.toNat ≠ 102)
    (plain : token.opcode.toNat ≠ 171) :
    CheckedArrives p s (CountedDispatch heap bp vm g data pos cap count token) :=
  req.countedPassing mapped ex safe write align top guard room read update aligned
    clear lookup table byte apart context depth minimal current bound lo (.inl range) legal plain

/-- In an active, plain context the linked method charges an eligible
opcode between OP_NOP and OP_TUCK and forwards the supplied registers. -/
theorem ReadCall.counted (req : ReadCall heap sp vm g data pos cap token s)
    (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode heap)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (safe : DisjointRead bp 104 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (write : Span p.writable bp 104) (align : bp.toNat % 8 = 0)
    (top : bp + 72 = sp) (guard : DataAccess p.readable (g + 16) 8)
    (room : (readLE heap (g + 16) 8).toNat < sp.toNat)
    (read : Span p.readable vm 440) (update : Span p.writable vm 440)
    (aligned : vm.toNat % 8 = 0)
    (clear : DisjointRead bp 104 vm 440)
    (lookup : DataAccess p.readable (record btcdRV64OpcodesBase token.opcode) 1)
    (table : DisjointRead bp 104 (record btcdRV64OpcodesBase token.opcode) 1)
    (byte : readLE heap (record btcdRV64OpcodesBase token.opcode) 1 =
      token.opcode.toBitVec.zeroExtend 64)
    (apart : DisjointRead vm 440 (record btcdRV64OpcodesBase token.opcode) 1)
    (context : readLE heap (vm + 424) 8 = 0) (depth : readLE heap (vm + 360) 8 = 0)
    (minimal : readLE heap (vm + 312) 1 = 0)
    (current : readLE heap (vm + 376) 8 = word count) (bound : count < 201)
    (lo : 96 < token.opcode.toNat) (hi : token.opcode.toNat ≤ 125)
    (legal : token.opcode.toNat ≠ 101 ∧ token.opcode.toNat ≠ 102) :
    CheckedArrives p s (CountedDispatch heap bp vm g data pos cap count token) := by
  exact req.countedInRange mapped ex safe write align top guard room read update aligned
    clear lookup table byte apart context depth minimal current bound lo (.inl hi) legal (by omega)

end BtcLean.Impl.ISA.RV64.Execute
