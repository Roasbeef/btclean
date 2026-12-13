import BtcLean.Impl.ISA.RV64.ExecuteNumberLive

/-!
  # Returning to the RV64 dispatcher after one byte allocation

  The allocator supplies a fresh slice and returns to its saved
  link. The frame proof recovers the exact arguments consumed by
  the linked encoder and append. The returned memory retains the
  identity of the fresh buffer.

  Checked claims:
  * The client encodes the number in the allocator's buffer.
  * The public Execute method reaches the allocator through the
    selected opcode, dispatcher and PushInt.
  * PushInt resumes the dispatcher through a checked return.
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

/-- The allocator returned a fresh buffer. PushInt then wrote its
first byte and installed a slice header on the original main stack. -/
def Numbered (p : Permissions) (protect : Word → Prop) (m : Memory)
    (old vm main ra buf : Word) (op : UInt8) (n : Nat) (out : Memory) : Prop :=
  ByteStorage p protect (numberBase old) buf ∧
  ∃ heap, Keeps protect (numberHeap m old vm ra op n) heap ∧ out = numbered heap vm main buf n

/-- The dispatcher regains its own frame after the checked PushInt return. -/
def Pushed (p : Permissions) (protect : Word → Prop) (m : Memory)
    (old vm main ra g buf : Word) (op : UInt8) (n : Nat) (t : State) : Prop :=
  t.pc = btcdRV64DispatchOpcodeBase + 482 ∧ t.regs 2 = dispatchBase old ∧ t.regs 27 = g ∧
    Numbered p protect m old vm main ra buf op n t.mem

/-- At any reached makeslice request from the positive push, one
successful runtime response suffices for the linked PushInt return.
The return does not require the allocator to initialize its bytes. -/
theorem returnNumber (path : CheckedTrace p start t)
    (call : NumberCall p (numberBase old) (r 27) t)
    (mem : t.mem = numberHeap s.mem old vm ra op n)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m)
    (code : Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
      (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (runtime : NumberRuntime p protect respond (numberBase old) (r 27) start)
    (lo : 0 < n) (hi : n ≤ 16) :
    ∃ buf u, ViaNumber p protect respond (numberBase old) (r 27) buf start u ∧
      Pushed p protect s.mem old vm main ra (r 27) buf op n u := by
  obtain ⟨⟨pc, a, heap⟩, answer, resume, storage⟩ := runtime t path call
  obtain ⟨dest, top, thread, keep⟩ := resume
  dsimp only at dest top thread keep storage
  rw [mem] at keep
  rw [call.2.1] at dest
  subst pc
  have liveNow := regions.kept h free frame keep
  have image := code.after liveNow
  have data := returnedFrame h
  have items := h.2.2.2.2.2.2.2.1
  have slot : Span p.writable main 24 := by simpa using items.2.1.field 0 24 (by decide)
  obtain ⟨link, saved, recv, val⟩ := regions.saved keep
  obtain ⟨before, u, tail, _, last, addr, stack, tg, same⟩ :=
    finishNumber (r := a) image.1 image.2.1 (image.2.2.1.mono regions.original)
      (data.engine.apart code.2.2.1) (itemApart items code.2.2.1)
      frame.read frame.aligned frame.engine frame.item regions.engine
      data.engine.1.2.1 data.engine.2.1 data.engine.2.2.1 slot items.2.2.1
      (data.engine.apart env.protectedFlag) (itemApart items env.protectedFlag)
      (env.protectedFlag.mono regions.original) env.flag (env.after liveNow).disabled
      storage (top.trans call.2.2.1) rfl link (by decide) saved recv val
      (regions.empty h clear frame keep) lo hi
  refine ⟨a 10, u, ⟨t, _, path, call, answer, ?_, rfl, storage, tail.tail last⟩,
    addr, stack.trans (number_top old), tg.trans (thread.trans call.2.2.2.1),
    storage, heap, keep, same⟩
  exact ⟨call.2.1.symm, top, thread, by rw [mem]; exact keep⟩

/-- On the engine returned for an empty scriptSig and a single
OP_1 through OP_16, public Execute reaches the dispatcher continuation
after one allocation and the checked PushInt return. -/
theorem firstPushed (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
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
      Pushed p protect s.mem old vm main ra (r 27) buf op n u := by
  have small : op.toNat ≤ 96 := by omega
  obtain ⟨t, run, req⟩ := firstDispatch ret env images ctx code table stack free apart
    size (by simp) (by simp) small ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨u, select, pos⟩ := req.positive h ctx dispatch table free frame.caller lo hi opcode
  obtain ⟨v, reach, call, mem⟩ := pos.request h ctx push support elem free frame room lo hi
  exact returnNumber (run.trans (select.trans reach)) call mem h env push free clear frame
    regions runtime lo hi

end BtcLean.Impl.ISA.RV64.Execute
