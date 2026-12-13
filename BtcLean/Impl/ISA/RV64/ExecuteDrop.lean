import BtcLean.Impl.ISA.RV64.ExecuteLimit

/-!
  # Step fields after the RV64 OP_0 push

  The two opcode calls use part of the Step argument area. Their
  stores miss the saved engine receiver. The tokenizer cursor has
  advanced, but the length and nil error survive the push.

  Checked claims:
  * The Step receiver remains in its slot.
  * The cursor is one and the tokenizer has no error.
  * The depths and counters agree with the first push.
  * For a single OP_0 the public call reaches DropN with count zero.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (record)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Tokenizer (oneMemory)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (publishOne advanceCursor)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State}

/-- The receiver slot lies outside both call frames and the first
stack item. The engine pointer is still the one Step saved. -/
theorem afterZero_receiver (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) :
    readLE (afterZero s.mem old vm main ra) (base old + 264) 8 = vm := by
  have outside : DisjointRead (opcodeBase old) 104 (base old + 264) 8 := by
    unfold opcodeBase base
    rw [BitVec.add_assoc]
    exact DisjointRead.atOffsets _ (by decide)
  have belowFrame : DisjointRead (dispatchBase old) 136 (base old + 264) 8 := by
    unfold dispatchBase base
    rw [BitVec.add_assoc]
    exact DisjointRead.atOffsets _ (by decide)
  have stack := (separate clear).1
  have depth := (stack.flip.storeField 296 8 (by decide)).field 264 8 (by decide)
  have items := h.2.2.2.2.2.2.2.1
  have slot : DisjointRead main 24 (base old + 264) 8 := by
    have eq : base old + 264 = old + 168 := by
      unfold base child
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    rw [eq]
    simpa using (items.2.2.2.storeField 0 24 (by decide)).field 168 8 (by decide)
  exact (pushedZero_read depth slot _).trans
    ((zeroFrame_framed _ _ _ _ _ _ _ belowFrame).trans
      ((opcodeStores_framed _ _ _ _ _ _ outside).trans (afterNext_receiver stack _ _ _)))

/-- Only the depth changes in the engine between the first token
and the two opcode returns. -/
theorem afterZero_engine {off : Word} {n : Nat}
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main)
    (fits : off.toNat + n ≤ 440)
    (away : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat) (ra : Word) :
    readLE (afterZero s.mem old vm main ra) (vm + off) n =
      readLE (opcodeMemory s.mem (base old) vm ra 0) (vm + off) n := by
  have item := (itemEngine h).field off.toNat n fits
  have stack := frame.engine.field off.toNat n fits
  have outer := (clear.field fits).2.1.storeField 56 104 (by decide)
  simp only [BitVec.ofNat_toNat] at item stack
  exact (pushedZero_read (DisjointRead.atOffsets _ away) item _).trans
    ((zeroFrame_framed _ _ _ _ _ _ _ stack).trans (opcodeStores_framed _ _ _ _ _ _ outer))

private theorem readCursor (m : Memory) (a : Word) :
    readLE (storeLE 4 m a 1) a 4 = 1 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]

/-- The first width-one token sets cursor one and retains the
script length and nil error. -/
theorem opcodeMemory_token (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) (op : UInt8) :
    let out := opcodeMemory s.mem (base old) vm ra op
    readLE out (vm + 204) 4 = 1 ∧ readLE out (vm + 184) 8 = r 11 ∧
    readLE out (vm + 248) 8 = 0 := by
  have fresh := freshAtNext h clear ra
  have slot := (separate clear).2
  have length := slot.field 184 8 (by decide)
  have err := slot.field 248 8 (by decide)
  simp (disch := decide) only [opcodeMemory, afterNext, oneMemory, publishOne, advanceCursor,
    store64, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  refine ⟨readCursor _ _, ?_, ?_⟩
  · exact (length.read_store _ _).trans (by simpa [BitVec.add_assoc] using fresh.2.1)
  exact (err.read_store _ _).trans (by simpa [BitVec.add_assoc] using fresh.2.2.2.2.2.1)

/-- The opcode counter begins at zero and the alternate and
conditional stacks are still empty after the push. -/
theorem afterZero_counts (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main) (ra : Word) :
    let out := afterZero s.mem old vm main ra
    readLE out (vm + 160) 8 = 0 ∧ readLE out (vm + 328) 8 = 0 ∧
      readLE out (vm + 360) 8 = 0 := by
  have data := returnedFrame h
  have original (off : Word) (fits : off.toNat + 8 ≤ 440)
      (away : ∀ i : Fin 8, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (tok : ∀ i : Fin 8, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE (afterZero s.mem old vm main ra) (vm + off) 8 =
        readLE (completed m vm pair script 0 cap r main alt) (vm + off) 8 := by
    obtain ⟨stack, slot⟩ := separate (clear.field fits)
    exact (afterZero_engine h clear frame fits away ra).trans
      ((afterNext_read slot (DisjointRead.atOffsets vm tok) _ _).trans
        ((prefix_framed _ _ _ _ _ _ stack).trans (data.bytes.read off 8 fits)))
  simp (disch := decide) only [original, completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, stacksModel, mainModel, stackStores, scriptsModel,
    assigned, ite_true, eq_self, fields, DisjointRead.read_field, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, Scan.read_eight]
  simp [readLE]

/-- The single-byte case reaches DropN after executing the initial
zero. The count is zero because the alternate stack is empty. -/
theorem AfterZero.drop (req : AfterZero live m s.mem old vm main ra (r 27) t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main)
    (size : r 11 = 1) :
    CheckedArrives p t (DropCall (afterZero s.mem old vm main ra) (base old) vm (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, nil, _, mem, header, _, kept⟩ := req
  dsimp only at addr top thread nil mem header kept
  subst pc out
  have data := returnedFrame h
  have layout := ctx.access.layout
  have method := images.method.after kept
  have one : readLE (afterZero s.mem old vm main ra) (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using header.2.1
  obtain ⟨idx, alt, depth⟩ := afterZero_counts h clear frame ra
  obtain ⟨⟨pc, a, out⟩, run, ready, stack, g, receiver, same⟩ :=
    stackLimit method.1 method.2.1 (region layout.read env.read)
      (aligned layout.read layout.aligned) data.engine.1.2.1 data.engine.2.2.1
      top nil (afterZero_receiver h clear ra) one alt
  dsimp only at ready stack g receiver same
  subst pc out
  obtain ⟨cursor, len, err⟩ := opcodeMemory_token h clear ra 0
  obtain ⟨u, path, done⟩ :=
    singleDone method.1 method.2.1 (data.engine.apart method.2.2.1)
      data.engine.1.2.1 data.engine.2.1 data.engine.2.2.1 receiver idx
      ((afterZero_engine h clear frame (by decide) (by decide) ra).trans err)
      ((afterZero_engine h clear frame (by decide) (by decide) ra).trans cursor)
      ((afterZero_engine h clear frame (by decide) (by decide) ra).trans (len.trans size))
      depth alt
  rw [stack, g, thread] at done
  exact ⟨u, run.trans path, done⟩

/-- For the one-byte OP_0 locking script and empty unlocking script,
Execute reaches the call to clear the empty alternate stack. -/
theorem dropAfterZero (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [0])
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (size : r 11 = 1) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (DropCall (afterZero s.mem old vm main ra) (base old) vm (r 27)) := by
  obtain ⟨t, run, req⟩ := firstZero ret env images ctx code dispatch table stack free apart
    frame size (by decide) (by decide) (by rfl) ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, step, result⟩ := req.drop success env images ctx clear frame size
  exact ⟨u, run.trans step, result⟩

end BtcLean.Impl.ISA.RV64.Execute
