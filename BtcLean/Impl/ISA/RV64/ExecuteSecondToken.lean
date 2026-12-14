import BtcLean.Impl.ISA.RV64.ExecuteTokenAt

/-!
  # The second RV64 Step token after OP_0

  The first push preserves the locking script and advances the
  tokenizer cursor and ordinal. The second call uses the resulting
  engine fields and the original script bytes.

  Checked claims:
  * The next Step starts at cursor one and ordinal zero.
  * Next returns the second live token with ordinal one and cursor
    two. Step calls executeOpcode with that record and no payload.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView publishOne advanceCursor)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {op : UInt8}

/-- The pointer and stored opcode ordinal after the first width-one
token come from the initial tokenizer and the ordinal increment. -/
theorem first_ordinal (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) :
    let out := opcodeMemory s.mem (base old) vm ra 0
    readLE out (vm + 176) 8 = r 10 ∧ (readLE out (vm + 208) 4).truncate 32 = 0 := by
  have slot := (separate clear).2.field 176 8 (by decide)
  have ptr := (freshAtNext h clear ra).1
  simp (disch := decide) only [opcodeMemory, afterNext, oneMemory, publishOne, advanceCursor,
    store64, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  exact ⟨(slot.read_store _ _).trans ptr, (readLE_store32 ..).trans rfl⟩

/-- The second Step prologue retains the live locking script at
cursor one, ordinal zero and a nil tokenizer error. -/
theorem second_view (h : Success p live old vm pair m r script 0 cap main alt s)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main)
    (free : StackClear live old) (size : r 11 = word pk.length) (ra : Word) :
    let out := stepStores (beforeDrop s.mem old vm main ra) (base old) vm
    Preserved live old 296 m out ∧ ScriptView out (vm + 176) (r 10) pk 1 ∧
    (readLE out (vm + 176 + 32) 4).truncate 32 = 0 ∧
    readLE out (vm + 176 + 72) 8 = 0 := by
  let out := stepStores (beforeDrop s.mem old vm main ra) (base old) vm
  have writes := stepStores_framed (beforeDrop s.mem old vm main ra) (base old) vm
  have kept : Preserved live old 296 m out := fun a n alive apart =>
    (writes a n (separate (free _ _ alive apart)).1).trans
      (beforeDrop_kept h free frame ra _ _ alive apart)
  have field (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (depth : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (idx : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat) :
      readLE (stepStores (beforeDrop s.mem old vm main ra) (base old) vm) (vm + off) n =
        readLE (opcodeMemory s.mem (base old) vm ra 0) (vm + off) n :=
    (writes _ _ (separate (clear.field fits)).1).trans
      (((DisjointRead.atOffsets vm idx).read_store _ _).trans
        (afterZero_engine h clear frame fits depth ra))
  obtain ⟨ptr, ordinal⟩ := first_ordinal h clear ra
  obtain ⟨cursor, len, err⟩ := opcodeMemory_token h clear ra 0
  refine ⟨kept, ⟨?_, ?_, ?_, ctx.afterBytes kept⟩, ?_, ?_⟩
  all_goals simp (disch := decide) only [BitVec.add_assoc, field]
  · exact ptr
  · exact len.trans size
  · erw [cursor]
    rfl
  · exact ordinal
  exact err

/-- The second tokenizer call uses the execution frame refreshed
by the new Step prologue. -/
def secondStores (heap : Memory) (old vm : Word) (op : UInt8) : Memory :=
  tokenStores (stepStores heap (base old) vm) (base old) vm 1 0 op

/-- The linked opcode method receives the second live opcode and
a nil data slice. The tokenizer now points past the second byte. -/
def SecondOpcode (heap : Memory) (old vm g data : Word) (pk : List UInt8) (op : UInt8)
    (t : State) : Prop :=
  OpcodeCall (secondStores heap old vm op) (base old) vm g op t ∧
  OneResult (stepStores heap (base old) vm) t.mem (vm + 176) data
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase pk 1 op ∧
  (readLE t.mem (vm + 176 + 32) 4).truncate 32 = 1

/-- On a width-one locking script starting with zero, the second
call to executeOpcode receives the actual second record, with
cursor two, ordinal one and a nil tokenizer error. -/
theorem secondOpcode (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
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
      (SecondOpcode (beforeDrop s.mem old vm main ra) old vm (r 27) (r 10) pk pk[1]) := by
  obtain ⟨t, path, req⟩ := secondNext ret env images ctx code dispatch table stack free apart
    frame item size more limit zero ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have data := returnedFrame success
  obtain ⟨kept, view, ord, nil⟩ := second_view success ctx clear frame free size ra
  obtain ⟨_, u, run, _, last, token⟩ := req.runAt data.engine env ctx free clear
    kept view ord nil more limit
  have trace := path.trans (run.tail last)
  have step := images.method.after data.kept
  have mapped := CheckedTrace.mapped trace step.1 step.2.1.2
  have layout := ctx.access.layout
  obtain ⟨v, call, reached⟩ := token.call mapped step.2.1 (region layout.read env.read)
    (aligned layout.read layout.aligned) data.engine.1.2.1 data.engine.2.2.1 (separate clear).1
  obtain ⟨_, _, _, _, memory, result⟩ := token
  have same := reached.2.2.2.2.2.2.2.2.2
  rw [memory] at reached
  refine ⟨v, trace.trans call, reached, ?_, ?_⟩
  · rw [same]
    exact result
  rw [same, result.2.2.2.1, ord]
  rfl

end BtcLean.Impl.ISA.RV64.Execute
