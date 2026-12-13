import BtcLean.Impl.ISA.X86.ExecuteNext

/-!
  # From the returned engine to executeOpcode on x86-64

  The first call consumes the script byte from the original locking
  script. The table record comes from the live table the constructor
  protected. The caller sees the same stack, engine and code, except
  for the nested frames and the tokenizer's field updates.

  Checked claims:
  * An empty unlocking script and a bounded nonempty width-one locking
    script reach executeOpcode with the first token.
  * The original opcode byte is at the record address in RBX.
  * The prefix preserves live reads outside the original frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE readByte)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s : State} {f : Flags} {pk : List UInt8}
  {respond : State → Option State} {op : UInt8}

/-- The memory after consuming the first token, before Step calls
executeOpcode. -/
def tokenMemory (heap : Memory) (sp vm bp ra : Word) (op : UInt8) : Memory :=
  afterNext (stepStores (saved (incoming heap sp ra) sp vm bp) sp vm) sp vm op

/-- The call to executeOpcode pushes a new return address over
the previous tokenizer link. -/
def opcodeMemory (heap : Memory) (sp vm bp ra : Word) (op : UInt8) : Memory :=
  storeLE 8 (tokenMemory heap sp vm bp ra op) (sp + 120) (btcdAMD64EngineStepBase + 331)

/-- All protected reads outside the original frame survive the
successful tokenizer return. -/
theorem tokenMemory_kept (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (bp ra : Word) (op : UInt8) :
    Preserved live old 296 m (tokenMemory heap (child old) vm bp ra op) := by
  intro a n alive outside
  have tok := (engine.apart alive).storeField 176 88 (by decide)
  have slot := (separate (free a n alive outside)).storeField 112 8 (by decide)
  exact (afterNext_read slot tok _ op).trans (prefix_kept free keep vm bp ra a n alive outside)

/-- The subsequent link push also preserves these live reads. -/
theorem opcodeMemory_kept (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (bp ra : Word) (op : UInt8) :
    Preserved live old 296 m (opcodeMemory heap (child old) vm bp ra op) := by
  intro a n alive outside
  have slot := (separate (free a n alive outside)).storeField 120 8 (by decide)
  exact (slot.read_store _ _).trans (tokenMemory_kept free keep engine bp ra op a n alive outside)

/-- The first call enters executeOpcode with the receiver, linked
record for the first opcode, empty payload, saved links and live tables. -/
def AtOpcode (heap : Memory) (sp fs vm bp ra g : Word) (op : UInt8) (s : State) : Prop :=
  OpcodeCall (tokenMemory heap sp vm bp ra op) sp fs vm g op s ∧
  LiveTables s.mem btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase

/-- The record pointer supplied by Step names the original opcode byte. -/
theorem AtOpcode.byte {sp g bp : Word} (h : AtOpcode heap sp fs vm bp ra g op s) :
    readLE s.mem (s.regs 3) 1 = op.toBitVec.zeroExtend 64 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, recordPtr, _⟩, tables⟩ := h
  rw [recordPtr, readByte, (tables.2 op).1]

/-- The caller's invocation on the returned engine reaches executeOpcode
with the first opcode of the nonempty width-one locking script when
the unlocking script is empty. -/
theorem firstOpcode (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (size : r 3 = word pk.length) (pos : 0 < pk.length) (limit : pk.length ≤ 10000)
    (ra : Word) :
    CheckedArrives p (invoke s ra)
      (AtOpcode s.mem (child old) fs vm (r 5) ra (r 14) pk[0]) := by
  obtain ⟨initial, t, path, req⟩ := firstNext ret env images ctx stack free apart ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have data := returnedFrame success
  obtain ⟨before, u, run, _, last, token⟩ :=
    req.run success env ctx free clear size pos limit
  have trace := path.trans (run.tail last)
  have ⟨_, _, _, _, _, _, _, _, memory, _⟩ := token
  have mem : u.mem = tokenMemory s.mem (child old) vm (r 5) ra pk[0] := memory
  have kept : Preserved live old 296 m u.mem := by
    rw [mem]
    exact tokenMemory_kept free data.kept data.engine (r 5) ra pk[0]
  have step := images.method.after kept
  have layout := ctx.access.layout
  obtain ⟨_, v, call, reached⟩ := token.call step.1 step.2.1 (region layout.read env.read)
    (region layout.write env.write) data.engine.1.2.1 (separate clear)
  rw [mem] at reached
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, pushed⟩ := reached
  have link : v.mem = opcodeMemory s.mem (child old) vm (r 5) ra pk[0] := pushed
  refine ⟨initial, v, trace.trans call, reached, ?_⟩
  rw [link]
  exact ctx.afterTables (opcodeMemory_kept free data.kept data.engine (r 5) ra pk[0])

end BtcLean.Impl.ISA.X86.Execute
