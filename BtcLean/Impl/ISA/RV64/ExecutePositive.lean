import BtcLean.Impl.ISA.RV64.ExecutePositiveFrame

/-!
  # Executing the first RV64 positive constant

  Both nested opcode returns forward a nil error to Step. The
  number byte stays in the fresh allocation, and the stack header
  names that allocation as its sole item.

  Checked claims:
  * The dispatcher and opcode method return to their saved links.
  * For an empty scriptSig and a single OP_1 through OP_16, Execute
    returns to Step after the push with one encoded item.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8}

/-- Step resumes with a nil error. The stack points to the one-byte
encoding and live data outside the constructor frame is preserved. -/
def AfterPositive (p : Permissions) (live protect : Word → Prop) (m heap : Memory)
    (old vm main ra g buf : Word) (op : UInt8) (n : Nat) (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 214 ∧ t.regs 2 = base old ∧ t.regs 27 = g ∧
  t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ Numbered p protect heap old vm main ra buf op n t.mem ∧
  SliceAt t.mem (vm + 288) main 1 1003 ∧ SliceAt t.mem main buf 1 9 ∧
  readLE t.mem buf 1 = BitVec.ofNat 64 n ∧ Preserved live old 296 m t.mem

/-- After PushInt, both checked returns restore the Step caller with
the encoded number and a nil error. -/
theorem Pushed.resume (req : Pushed p protect s.mem old vm main ra (r 27) buf op n t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (hi : n ≤ 16) :
    Returns p t (AfterPositive p live protect m s.mem old vm main ra (r 27) buf op n) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, result⟩ := req
  dsimp only at addr top thread result
  subst pc
  have kept := result.kept regions h free frame
  have links := result.links regions frame
  have fields := result.fields regions h clear frame hi
  have access : DataAccess p.readable (dispatchBase old) 8 :=
    ⟨frame.caller.aligned, by simpa using frame.caller.read.field 0 8 (by decide)⟩
  have next : DataAccess p.readable (opcodeBase old) 8 := by
    rw [← dispatch_top]
    exact Spend.rvSlot frame.caller.read frame.caller.aligned (by decide) (by decide) (by decide)
  obtain ⟨_, ⟨pc, a, heap⟩, run, _, last, dest, back, tg, same, nil, unused⟩ :=
    leavePositive (dispatch.after kept).1 dispatch.2.1 top links.1 (by decide) access
  dsimp only at dest back tg same nil unused
  subst pc heap
  obtain ⟨before, u, tail, ret, finalStep, dest, rsp, g, eq, noErr, zero⟩ :=
    leaveOpcode (code.after kept).1 code.2.1 (back.trans (dispatch_top old)) links.2
      (by decide) next
  refine ⟨before, u, (run.tail last).trans tail, ret, finalStep, dest, rsp.trans (opcode_top old),
    g.trans (tg.trans thread), noErr.trans nil, zero.trans unused, ?_⟩
  rw [eq]
  exact ⟨result, fields.1, fields.2.1, fields.2.2, kept⟩

/-- For a single positive constant on the returned engine, the linked
Execute path reaches Step after both opcode calls, with the specified
number on the stack. The sole runtime transition allocates nine bytes. -/
theorem firstPositive (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [op])
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (push : Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
      (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
      (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (room : (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat)
    (size : r 11 = 1) (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word) (runtime : NumberRuntime p protect respond (numberBase old) (r 27) (invoke s ra)) :
    ∃ buf u, ViaNumber p protect respond (numberBase old) (r 27) buf (invoke s ra) u ∧
      AfterPositive p live protect m s.mem old vm main ra (r 27) buf op n u := by
  obtain ⟨buf, t, path, result⟩ := firstPushed ret env images ctx code dispatch push support
    elem table stack free apart frame regions room size lo hi opcode ra runtime
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨_, u, trace, _, last, saved⟩ :=
    result.resume h code dispatch free clear frame regions hi
  exact ⟨buf, u, path.append (trace.tail last), saved⟩

end BtcLean.Impl.ISA.RV64.Execute
