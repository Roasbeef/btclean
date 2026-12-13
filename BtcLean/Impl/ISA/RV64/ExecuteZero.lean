import BtcLean.Impl.ISA.RV64.ExecuteZeroFrame

/-!
  # Return to Step after the first RV64 OP_0

  The two nested calls must restore the Step stack and report a
  nil error. The original locking script supplies the zero byte.

  Checked claims:
  * A first OP_0 dispatch returns to the linked opcode method.
  * The opcode method returns to Step with a nil error.
  * From the public Execute entry the first OP_0 leaves one nil
    slice on the main stack and preserves live caller reads.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State}

/-- The dispatcher returns a nil error to the opcode method
with the full effect of pushing the first zero. -/
def ZeroDispatched (heap : Memory) (old vm main ra g : Word) (t : State) : Prop :=
  t.pc = btcdRV64ExecuteOpcodeBase + 690 ∧ t.regs 2 = opcodeBase old ∧
  t.regs 27 = g ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.mem = afterZero heap old vm main ra

/-- The first dispatcher call for OP_0 returns to executeOpcode,
using the linked table, constructor stack header and allocation bounds. -/
theorem DispatchCall.zero (req : DispatchCall s.mem old vm ra (r 27) 0 t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) :
    Returns p t (ZeroDispatched s.mem old vm main ra (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, link, top, thread, ptr, recPtr, nil, _, _, mem⟩ := req
  dsimp only at addr link top thread ptr recPtr nil mem
  subst pc out
  have data := returnedFrame h
  have items := h.2.2.2.2.2.2.2.1
  have kept := dispatchMemory_kept free data.kept data.engine ra 0
  have image := code.after kept
  have liveTable := ctx.afterTables kept
  have byte : readLE (dispatchMemory s.mem old vm ra 0) (rs 11) 1 = 0 := by
    rw [recPtr, readByte, (liveTable.2 0).1]
    rfl
  have record : DisjointRead (dispatchBase old) 136 (rs 11) 1 := by
    rw [recPtr]
    exact (frame.outside _ _ ctx.records ctx.outside.2.2.1).field 0 1 (by decide)
  have slot : Span p.writable main 24 := by simpa using items.2.1.field 0 24 (by decide)
  have read : DataAccess p.readable (dispatchBase old) 8 :=
    ⟨frame.aligned, by simpa using frame.read.field 0 8 (by decide)⟩
  have room := dispatchRoom (p := p) ctx.access.layout.write ctx.room
  obtain ⟨before, u, run, ret, last, dest, back, tg, noErr, unused, same⟩ :=
    dispatchZero (r := rs) image.1 image.2.1 (frame.outside _ _ code.2.2.1 code.2.2.2)
      (data.engine.apart code.2.2.1) (itemApart items code.2.2.1) frame.write frame.aligned
      read (top.trans (dispatch_top old).symm) (by rw [thread]; exact ctx.access.guard)
      (by rw [thread, kept _ _ ctx.guard ctx.apart]; exact room)
      (by rw [recPtr]; exact recordAccess table 0) byte record ptr frame.engine frame.item
      data.engine.1.2.1 data.engine.2.1 data.engine.2.2.1 slot items.2.2.1
      (frame.outside _ _ env.protectedFlag env.separate) (data.engine.apart env.protectedFlag)
      (itemApart items env.protectedFlag) env.flag (env.after kept).disabled
      (dispatchEmpty h clear ra 0) (by rw [link]; decide)
  rw [link, nil] at same
  exact ⟨before, u, run, ret, last, dest.trans link, back.trans top, tg.trans thread, noErr,
    unused, same⟩

/-- Step has regained the engine stack frame. The nil error accompanies
a single nil slice and the original live reads outside the frame. -/
def AfterZero (live : Word → Prop) (m heap : Memory) (old vm main ra g : Word) (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 214 ∧ t.regs 2 = base old ∧ t.regs 27 = g ∧
  t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.mem = afterZero heap old vm main ra ∧
  SliceAt t.mem (vm + 288) main 1 1003 ∧ SliceAt t.mem main 0 0 0 ∧
  Preserved live old 296 m t.mem

/-- The opcode method loads the preserved link and returns to Step
with a successful push, forwarding the nil error. -/
theorem ZeroDispatched.resume (req : ZeroDispatched s.mem old vm main ra (r 27) t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main) :
    Returns p t (AfterZero live m s.mem old vm main ra (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, nil, unused, mem⟩ := req
  dsimp only at addr top thread nil unused mem
  subst pc out
  have kept := afterZero_kept h free frame ra
  have access : DataAccess p.readable (opcodeBase old) 8 := by
    rw [← dispatch_top]
    exact Spend.rvSlot frame.read frame.aligned (by decide) (by decide) (by decide)
  obtain ⟨before, u, run, ret, last, dest, back, tg, same, noErr, zero⟩ :=
    leaveOpcode (code.after kept).1 code.2.1 top (afterZero_link frame s.mem ra)
      (by decide) access
  have fields := zeroReturn_fields (dispatchEmpty h clear ra 0) frame.engine (itemEngine h)
    (btcdRV64ExecuteOpcodeBase + 690) 0
  refine ⟨before, u, run, ret, last, dest, back.trans (opcode_top old), tg.trans thread,
    noErr.trans nil, zero.trans unused, same, ?_⟩
  rw [same]
  exact ⟨fields.1, fields.2, kept⟩

/-- For an empty unlocking script and a bounded width-one locking
script starting with OP_0, Execute reaches Step after the push with
one nil slice, a nil error and the caller's live inputs preserved. -/
theorem firstZero (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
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
    (size : r 11 = word pk.length) (pos : 0 < pk.length) (limit : pk.length ≤ 10000)
    (zero : pk[0] = 0) (ra : Word) :
    CheckedArrives p (invoke s ra) (AfterZero live m s.mem old vm main ra (r 27)) := by
  obtain ⟨t, run, req⟩ := firstDispatch ret env images ctx code table stack free apart size
    pos limit (by rw [zero]; decide) ra
  rw [zero] at req
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, push, _, last, pushed⟩ := req.zero success env ctx dispatch table free clear frame
  obtain ⟨_, v, back, _, endStep, result⟩ := pushed.resume success code free clear frame
  exact ⟨v, run.trans ((push.tail last).trans (back.tail endStep)), result⟩

end BtcLean.Impl.ISA.RV64.Execute
