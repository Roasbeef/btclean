import BtcLean.Impl.ISA.X86.ExecuteNopContext

/-!
  # Reaching the linked OP_NOP handler on x86-64

  The second tokenizer return gives Step a live record pointer.
  Step uses the saved receiver and nil data slice. The two linked
  dispatch stages use the record byte before and after the count store.

  Checked claims:
  * A successful later width-one token reaches executeOpcode.
  * For OP_NOP, the linked dispatcher reads the mapped target table
    and enters the handler with its original register arguments.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t start : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Step branches on Next's successful return, reloads the receiver
and calls executeOpcode with the published fields. -/
theorem TokenAt.call {op : UInt8} {pos : Nat} {data : Word}
    (h : TokenAt heap sp fs vm g data pk pos op t)
    (saved : readLE t.mem (sp + 384) 8 = vm)
    (mapped : BtcLean.Impl.Btcd.RiscV.Text.Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep t.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (read : UserSpan p.readable sp 440) (write : UserSpan p.writable sp 440)
    (engine : UserSpan p.readable vm 440) :
    CheckedArrives p t (OpcodeCall t.mem sp fs vm g op) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, yes, mem, result⟩ := h
  dsimp only at addr top base thread seg lo hi yes mem result mapped saved
  subst pc tls
  have slot : readLE out (sp + 384#64) 8 = vm := saved
  obtain ⟨_, _, _, _, opcode, ptr, len, capacity, _⟩ := result
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at opcode ptr len capacity
  x86_block mapped
  rw [yes, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, slot]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  iterate 4 refine ⟨Spend.xSlot engine (by decide), ?_⟩
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, base, thread, rfl, lo, hi,
    rfl, opcode, ptr, len, capacity, rfl⟩
  dsimp only
  decide

/-- Before control reaches the handler, the original protected
inputs survive all the stores in the two method prologues. -/
theorem nopOutputAt_kept (n : Nat) (free : StackClear live old)
    (keep : Preserved live old 296 m heap) (engine : Allocated p live old vm 440) :
    Preserved live old 296 m (nopOutputAt heap (child old) vm n) := by
  intro a width alive outside
  have safe := separate (free a width alive outside)
  exact (nopOutputAt_read n (fun i hi => le_trans (by decide : 152 ≤ 440) (safe i hi))
    ((engine.apart alive).storeField 376 8 (by decide)) heap).trans (keep a width alive outside)

/-- The count store and dispatch link leave all protected reads
outside the constructor frame unchanged. -/
private theorem nopDispatchAt_kept (n : Nat) (free : StackClear live old)
    (keep : Preserved live old 296 m heap) (engine : Allocated p live old vm 440) :
    Preserved live old 296 m (nopStoresAt (nopInspect heap (child old)) (child old) vm n) := by
  intro a width alive outside
  have safe := separate (free a width alive outside)
  have low : DisjointRead (child old) 152 a width :=
    fun i hi => le_trans (by decide) (safe i hi)
  exact ((safe.storeField 40 8 (by decide)).read_store _ _).trans
    (((engine.apart alive).storeField 376 8 (by decide)).read_store _ _ |>.trans
      ((nopInspect_framed _ _ _ _ low).trans (keep a width alive outside)))

/-- Before control reaches the handler, the original protected
inputs survive all the stores in the two method prologues. -/
theorem nopOutput_kept (free : StackClear live old)
    (keep : Preserved live old 296 m heap) (engine : Allocated p live old vm 440) :
    Preserved live old 296 m (nopOutput heap (child old) vm) :=
  nopOutputAt_kept 1 free keep engine

/-- The count store and dispatch link leave all protected reads
outside the constructor frame unchanged. -/
theorem nopDispatch_kept (free : StackClear live old)
    (keep : Preserved live old 296 m heap) (engine : Allocated p live old vm 440) :
    Preserved live old 296 m (nopStores (nopInspect heap (child old)) (child old) vm) :=
  nopDispatchAt_kept 1 free keep engine

private theorem OpcodeCall.nopWith {n : Nat} (counter : CountNop p n)
    (call : OpcodeCall heap (child old) fs vm (r 14) 97 t)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m) (free : StackClear live old)
    (clear : Clear old vm 440) (keep : Preserved live old 296 m heap)
    (tap : readLE heap (vm + 424) 8 = 0) (context : NopContextAt heap vm n) :
    CheckedArrives p t
      (Handler (nopStoresAt (nopInspect heap (child old)) (child old) vm (n + 1))
        (child old) fs vm (r 14) 97) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, opcode, nil, len, capacity, mem⟩ := call
  dsimp only at addr top base thread seg lo hi ptr opcode nil len capacity mem
  subst pc out tls
  have spill : Preserved live old 296 m
      (storeLE 8 heap (child old + 120) (btcdAMD64EngineStepBase + 331)) := by
    intro a n alive outside
    have gap := separate (free a n alive outside)
    exact ((gap.storeField 120 8 (by decide)).read_store _ _).trans (keep a n alive outside)
  have image := code.execute.after spill
  have safe := separate (free _ _ image.2.2.1 image.2.2.2)
  have write : UserSpan p.writable (child old) 440 := region ctx.access.layout.write env.write
  obtain ⟨initial, ⟨pc, a, fl, out, tls⟩, run, load, stack, frame, g, segment, l, u,
    receiver, recPtr, payload, length, cap', saved⟩ :=
    opcodeEntry (f := flags) (fs := fs) image.1 image.2.1 safe write top
      (by rw [thread]; exact ctx.access.guard) (by
        rw [thread, spill _ _ ctx.guard ctx.apart]
        exact enough write ctx.room (by decide))
  dsimp only at load stack frame g segment l u receiver recPtr payload length cap' saved
  rw [base, nil] at saved
  subst pc out tls
  have inspect : Preserved live old 296 m (nopInspect heap (child old)) := by
    intro a n alive outside
    have gap := separate (free a n alive outside)
    exact (nopInspect_framed _ _ _ _ (fun i hi => le_trans (by decide) (gap i hi))).trans
      (keep a n alive outside)
  have recordByte : readLE (nopInspect heap (child old))
      (record btcdAMD64OpcodesBase 97) 1 = 97 := by
    rw [readByte, ((ctx.afterTables inspect).2 97).1]
    rfl
  have access : DisjointRead vm 440 (record btcdAMD64OpcodesBase 97) 1 :=
    (engine.apart ctx.records).field (97 * 32) 1 (by decide)
  have same (off : Word) (n : Nat) (fit : off.toNat + n ≤ 440) :
      readLE (nopInspect heap (child old)) (vm + off) n = readLE heap (vm + off) n := by
    have gap := (separate clear).field off.toNat n fit
    simp only [BitVec.ofNat_toNat] at gap
    exact nopInspect_framed _ _ _ _ fun i hi => le_trans (by decide) (gap i hi)
  have value := recPtr.trans opcode
  obtain ⟨count, depth, _, minimal⟩ := context
  obtain ⟨_, ⟨pc, b, fl', out, tls⟩, check, start, pos, bp', tg, seg', l', u',
      obj, rec', pay, size, room, stored⟩ :=
    counter (r := a) (f := fl) (fs := fs) (code.execute.after inspect).1 image.2.1
      (by rw [value]; exact recordAccess code.table 97) (by rw [value]; exact recordByte)
      engine.1.2.1 engine.2.1 (engine.apart image.2.2.1) (by rw [value]; exact access)
      ((same _ _ (by decide)).trans count) ((same _ _ (by decide)).trans tap)
      ((same _ _ (by decide)).trans depth) ((same _ _ (by decide)).trans minimal)
      (receiver.trans ptr) stack write
  dsimp only at start pos bp' tg seg' l' u' obj rec' pay size room stored
  subst pc out tls
  have before := nopDispatchAt_kept (n + 1) free keep engine
  have dispatch := code.dispatch.after before
  have goroutine := tg.trans (g.trans thread)
  obtain ⟨_, v, enter, jump⟩ :=
    dispatchEntry (f := fl') (fs := fs) dispatch.1 dispatch.2.1
      (separate (free _ _ dispatch.2.2.1 dispatch.2.2.2)) write pos (bp'.trans frame)
      (by rw [goroutine]; exact ctx.access.guard)
      (by rw [goroutine, before _ _ ctx.guard ctx.apart]; exact enough write ctx.room (by decide))
      obj (rec'.trans value) (pay.trans (payload.trans nil)) (size.trans (length.trans len))
      (room.trans (cap'.trans capacity)) (l'.trans (l.trans lo)) (u'.trans (u.trans hi))
  rw [goroutine] at jump
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, frame⟩ := jump
  have kept : Preserved live old 296 m v.mem := by
    rw [frame]
    exact nopOutputAt_kept (n + 1) free keep engine
  obtain ⟨_, w, trace, result⟩ :=
    jump.run (code.dispatch.after kept).1 dispatch.2.1 (code.targets.after kept).1
      code.targets.2.1 code.table ((ctx.afterTables kept).2 97).1
  exact ⟨initial, w, run.trans (check.trans (enter.trans trace)), result⟩

/-- When the operation count is below 201, a call for OP_NOP
reaches the linked handler with the incremented count. -/
theorem OpcodeCall.nopAt {n : Nat} (bound : n < 201)
    (call : OpcodeCall heap (child old) fs vm (r 14) 97 t)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m) (free : StackClear live old)
    (clear : Clear old vm 440) (keep : Preserved live old 296 m heap)
    (tap : readLE heap (vm + 424) 8 = 0) (context : NopContextAt heap vm n) :
    CheckedArrives p t
      (Handler (nopStoresAt (nopInspect heap (child old)) (child old) vm (n + 1))
        (child old) fs vm (r 14) 97) :=
  call.nopWith (countNopAt bound) engine env ctx code free clear keep tap context

/-- When Step calls executeOpcode for OP_NOP, both dispatch stages
read its original record and select the linked OP_NOP handler. -/
theorem OpcodeCall.nop (call : OpcodeCall heap (child old) fs vm (r 14) 97 t)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m) (free : StackClear live old)
    (clear : Clear old vm 440) (keep : Preserved live old 296 m heap)
    (tap : readLE heap (vm + 424) 8 = 0) (context : NopContext heap vm) :
    CheckedArrives p t
      (Handler (nopStores (nopInspect heap (child old)) (child old) vm)
        (child old) fs vm (r 14) 97) := by
  apply call.nopWith (n := 0) _ engine env ctx code free clear keep tap context
  intro m r f sp fs vm
  exact countNop

end BtcLean.Impl.ISA.X86.Execute
