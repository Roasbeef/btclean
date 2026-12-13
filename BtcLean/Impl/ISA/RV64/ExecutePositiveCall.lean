import BtcLean.Impl.ISA.RV64.ExecuteNumberReturn

/-!
  # The RV64 dispatcher call for a positive constant

  The dispatcher saves its two words before loading the linked
  record. The next call receives the main stack header and the
  decoded number. It has its own link below the dispatcher frame.

  Checked claims:
  * The first positive constant reaches PushInt from dispatchOpcode.
  * The saved caller inputs and code survive the two entry stores.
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

/-- The dispatcher saves only its return link and the nil payload pointer
before calling PushInt with the decoded number. -/
def numberEntry (heap : Memory) (old vm ra : Word) (op : UInt8) : Memory :=
  dispatchStores (dispatchMemory heap old vm ra op) (dispatchBase old)
    (btcdRV64ExecuteOpcodeBase + 690) 0

/-- The dispatcher writes preserve the live inputs and code. -/
theorem numberEntry_kept (h : Success p live old vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : DispatchStack p live old vm main)
    (ra : Word) (op : UInt8) : Preserved live old 296 m (numberEntry s.mem old vm ra op) := by
  have data := returnedFrame h
  intro a k span sep
  exact (dispatchStores_framed _ _ _ _ _ _ (frame.outside _ _ span sep)).trans
    (dispatchMemory_kept free data.kept data.engine ra op a k span sep)

/-- The receiver, stack and link at PushInt entry on the first positive constant. -/
def AtNumber (heap : Memory) (old vm ra g : Word) (op : UInt8) (n : Nat) (t : State) : Prop :=
  t.pc = btcdRV64PushIntBase ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + 482 ∧
  t.regs 2 = dispatchBase old ∧ t.regs 27 = g ∧ t.regs 10 = vm + 288 ∧
  t.regs 11 = BitVec.ofNat 64 n ∧ t.mem = numberEntry heap old vm ra op

/-- With a live record for OP_1 through OP_16, the linked dispatcher
calls the stack's PushInt method with the specified number. -/
theorem DispatchCall.positive (req : DispatchCall s.mem old vm ra (r 27) op t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (ctx : Parsing p live m old (r 27) (r 10) [op])
    (code : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (frame : DispatchStack p live old vm main)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n) :
    CheckedArrives p t (AtNumber s.mem old vm ra (r 27) op n) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, link, top, thread, ptr, recPtr, nil, _, _, mem⟩ := req
  dsimp only at addr link top thread ptr recPtr nil mem
  subst pc out
  have data := returnedFrame h
  have kept := dispatchMemory_kept free data.kept data.engine ra op
  have image := code.after kept
  have liveTable := ctx.afterTables kept
  have byte : readLE (dispatchMemory s.mem old vm ra op) (rs 11) 1 =
      BitVec.ofNat 64 op.toNat := by
    rw [recPtr, readByte, (liveTable.2 op).1]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  have record : DisjointRead (dispatchBase old) 136 (rs 11) 1 := by
    rw [recPtr]
    exact (frame.outside _ _ ctx.records ctx.outside.2.2.1).field (op.toNat * 32) 1 (by omega)
  have room := dispatchRoom (p := p) ctx.access.layout.write ctx.room
  obtain ⟨⟨pc, a, heap⟩, run, dest, sp', g', receiver, record', _, _, _, eq⟩ :=
    dispatchEntry (r := rs) image.1 image.2.1 (frame.outside _ _ code.2.2.1 code.2.2.2)
      frame.write frame.aligned (top.trans (dispatch_top old).symm)
      (by rw [thread]; exact ctx.access.guard)
      (by rw [thread, kept _ _ ctx.guard ctx.apart]; exact room)
  dsimp only at dest sp' g' receiver record' eq
  subst pc heap
  have after := code.after (numberEntry_kept h free frame ra op)
  have stores := dispatchStores_framed (dispatchMemory s.mem old vm ra op)
    (dispatchBase old) (rs 1) (rs 12)
  rw [link, nil] at run stores
  have probe : DataAccess p.readable vm 1 :=
    ⟨Nat.mod_one _, by simpa using data.engine.1.2.1.field 0 1 (by decide)⟩
  have num : (BitVec.ofNat 64 op.toNat).toNat = 80 + n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), opcode]
  obtain ⟨u, call, pc, back, stack, tg, obj, arg, same⟩ :=
    selectPositive (r := a) (val := BitVec.ofNat 64 op.toNat) after.1 after.2.1
      (by rw [record', recPtr]; exact recordAccess table op)
      (by rw [record']; exact (stores _ _ record).trans byte)
      (by omega) (by omega) (by rw [receiver, ptr]; exact probe)
  refine ⟨u, run.trans call, pc, back, stack.trans sp', tg.trans (g'.trans thread), ?_, ?_, same⟩
  · rw [obj, receiver, ptr]
  rw [arg, opcode, BitVec.ofNat_add, BitVec.add_comm]
  exact BitVec.add_sub_cancel _ _

end BtcLean.Impl.ISA.RV64.Execute
