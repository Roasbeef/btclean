import BtcLean.Impl.ISA.RV64.ExecuteNopReturn

/-!
  # RV64 state between consecutive OP_NOPs

  The operation count excludes OP_0 while the cursor and opcode
  index include it. At a nonterminal return the cursor and index
  are one greater than the number of completed NOPs.

  Checked claims:
  * OP_0 on a longer width-one script establishes the initial state.
  * From this state Step reaches executeOpcode on the next OP_NOP
    and returns from the opcode method with a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra g : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {k n : Nat}

/-- Step is about to return false after k NOPs. It retains the singleton
operand. The next prologue exposes cursor k + 1 and ordinal k. -/
def SingletonReady (live : Word → Prop) (m : Memory)
    (old vm main ra buf len capacity g data : Word)
    (pk : List UInt8) (k : Nat) (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 1236 ∧ t.regs 2 = base old ∧ t.regs 27 = g ∧
  SingletonData live m old vm main ra buf len capacity t.mem ∧
  readLE t.mem (vm + 376) 8 = word k ∧ readLE t.mem (vm + 160) 8 = word (k + 1) ∧
  let out := stepStores t.mem (base old) vm
  ScriptView out (vm + 176) data pk (k + 1) ∧
  (readLE out (vm + 176 + 32) 4).truncate 32 = BitVec.ofNat 32 k ∧
  readLE out (vm + 176 + 72) 8 = 0

/-- Step is about to return false after k NOPs. It retains the nil
operand. The next prologue exposes cursor k + 1 and ordinal k. -/
def NopReady (live : Word → Prop) (m : Memory) (old vm main ra g data : Word)
    (pk : List UInt8) (k : Nat) (t : State) : Prop :=
  SingletonReady live m old vm main ra 0 0 0 g data pk k t

/-- The opening empty push on a bounded script with a width-one
suffix leaves the operation count zero and the cursor at one. -/
theorem firstNop (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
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
    (size : r 11 = word pk.length) (more : 1 < pk.length) (limit : pk.length ≤ 10000)
    (zero : pk[0] = 0) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (NopReady live m old vm main ra (r 27) (r 10) pk 0) := by
  obtain ⟨t, run, req⟩ := firstZero ret env images ctx code dispatch table stack free apart
    frame size (by omega) limit zero ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, step, pc, top, g, mem⟩ :=
    req.more success env images ctx clear frame size more limit
  obtain ⟨_, view, ord, nil⟩ := second_view success ctx clear frame free size ra
  obtain ⟨_, _, _, _, count, index⟩ := repeat_fields success clear frame ra
  refine ⟨u, run.trans step, pc, top, g, ?_⟩
  rw [mem]
  exact ⟨repeat_data success clear item frame free ra, count, index, view, ord, nil⟩

/-- If the next byte is a NOP, the repeated call to Next publishes
its record and Step passes that record to the opcode method. -/
theorem SingletonReady.token {buf len capacity : Word}
    (req : SingletonReady live m old vm main ra buf len capacity (r 27) (r 10) pk k t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (limit : pk.length ≤ 10000) (inside : k + 1 < pk.length)
    (nop : pk[k + 1] = 97)
    (reach : CheckedArrives p t (ToNext t.mem (base old) vm (r 27))) :
    ∃ w, CheckedTrace p t w ∧ OpcodeCall (nopToken k t.mem old vm) (base old) vm (r 27) 97 w ∧
    OneResult (stepStores t.mem (base old) vm) (nopToken k t.mem old vm) (vm + 176) (r 10)
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase pk (k + 1) 97 := by
  obtain ⟨_, _, _, data, _, _, view, ord, nil⟩ := req
  have engine := (returnedFrame h).engine
  have keep := data.2.2.2.2.2.2.2
  have kept : Preserved live old 296 m (stepStores t.mem (base old) vm) :=
    fun a n alive away => (stepStores_framed _ _ _ a n (separate (free a n alive away)).1).trans
      (keep a n alive away)
  obtain ⟨u, path, call⟩ := reach
  obtain ⟨_, v, trace, _, last, token⟩ := call.runAt engine env ctx free clear kept view
    ord nil inside limit
  rw [nop] at token
  have run := path.trans (trace.tail last)
  have mapped := CheckedTrace.mapped run (images.method.after keep).1 images.method.2.1.2
  have layout := ctx.access.layout
  obtain ⟨w, resume, opcode⟩ :=
    token.call mapped images.method.2.1 (region layout.read env.read)
      (aligned layout.read layout.aligned) engine.1.2.1 engine.2.2.1 (separate clear).1
  obtain ⟨_, _, _, _, memory, published⟩ := token
  rw [memory] at opcode published
  exact ⟨w, run.trans resume, opcode, published⟩

/-- The nonterminal return, next tokenizer call and both linked
opcode methods execute one more NOP. The tokenizer publishes the
actual live record and the engine contains the incremented count. -/
theorem SingletonReady.run {buf len capacity : Word}
    (req : SingletonReady live m old vm main ra buf len capacity (r 27) (r 10) pk k t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) (item : Clear old main 24)
    (limit : pk.length ≤ 10000) (inside : k + 1 < pk.length)
    (nop : pk[k + 1] = 97) (bound : k < 201) :
    CheckedArrives p t
      (AfterSingletonNop k live m t.mem old vm main ra buf len capacity (r 27)) ∧
    OneResult (stepStores t.mem (base old) vm) (nopToken k t.mem old vm) (vm + 176) (r 10)
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase pk (k + 1) 97 := by
  obtain ⟨pc, top, g, data, count, _⟩ := id req
  have engine := (returnedFrame h).engine
  obtain ⟨w, run, opcode, published⟩ :=
    SingletonReady.token req h env images ctx free clear limit inside nop
      (repeatSingleton pc top g data env images ctx free engine clear)
  obtain ⟨x, dispatchPath, request⟩ :=
    OpcodeCall.nopSingleton (countNopAt bound) opcode data count
      h env ctx code table free clear frame
  obtain ⟨y, finish, result⟩ := request.finishSingleton data
    (data.throughNopAt k engine clear item (itemEngine h) frame free) engine
    ctx code dispatch table free frame
  exact ⟨⟨y, run.trans (dispatchPath.trans finish), result⟩, published⟩

/-- When the first item is nil, the next NOP updates the count and
returns through both linked opcode methods without changing it. -/
theorem NopReady.run (req : NopReady live m old vm main ra (r 27) (r 10) pk k t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) (item : Clear old main 24)
    (limit : pk.length ≤ 10000) (inside : k + 1 < pk.length)
    (nop : pk[k + 1] = 97) (bound : k < 201) :
    CheckedArrives p t (AfterNopAt k live m t.mem old vm main ra (r 27)) ∧
    OneResult (stepStores t.mem (base old) vm) (nopToken k t.mem old vm) (vm + 176) (r 10)
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase pk (k + 1) 97 := by
  obtain ⟨pc, top, g, data, count, _⟩ := id req
  have engine := (returnedFrame h).engine
  obtain ⟨w, run, opcode, published⟩ :=
    SingletonReady.token req h env images ctx free clear limit inside nop
      (repeatStep pc top g data env images ctx free engine clear)
  obtain ⟨x, dispatchPath, request⟩ := OpcodeCall.nopWith (countNopAt bound) opcode data count
    h env ctx code table free clear frame
  obtain ⟨y, finish, result⟩ := request.finishWith data
    (StepData.throughNopAt k data engine clear item (itemEngine h) frame free) engine
    ctx code dispatch table free frame
  exact ⟨⟨y, run.trans (dispatchPath.trans finish), result⟩, published⟩

end BtcLean.Impl.ISA.RV64.Execute
