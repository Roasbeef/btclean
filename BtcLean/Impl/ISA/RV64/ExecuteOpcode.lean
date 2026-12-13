import BtcLean.Impl.ISA.RV64.ExecuteNext

/-!
  # From the returned engine to executeOpcode on RV64

  The first call consumes the script byte from the original locking
  script. The table record comes from the live table the constructor
  protected. The caller sees the same stack, engine and code, except
  for the nested frames and the tokenizer's field updates.

  Checked claims:
  * An empty unlocking script and a bounded nonempty width-one locking
    script reach executeOpcode with the first token.
  * The original opcode byte is at the record address in X11.
  * The prefix preserves live reads outside the original frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State} {op : UInt8}

/-- The spills and tokenizer writes from Execute entry to the first
opcode call on the returned engine. -/
def opcodeMemory (heap : Memory) (sp vm ra : Word) (op : UInt8) : Memory :=
  afterNext (stepStores (saved heap sp vm ra) sp vm) sp vm op

/-- All live reads outside the original frame survive the first token
and the call to executeOpcode. -/
theorem opcodeMemory_kept (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (ra : Word) (op : UInt8) :
    Preserved live old 296 m (opcodeMemory heap (base old) vm ra op) := by
  intro a n alive outside
  have tok := (engine.apart alive).storeField 176 88 (by decide)
  have slot := (separate (free a n alive outside)).2
  exact (afterNext_read slot tok _ op).trans (prefix_kept free keep vm ra a n alive outside)

/-- The first call enters executeOpcode with the receiver, linked
record for the first opcode, empty payload, saved links and live tables. -/
def AtOpcode (heap : Memory) (sp vm ra g : Word) (op : UInt8) (s : State) : Prop :=
  OpcodeCall (opcodeMemory heap sp vm ra op) sp vm g op s ∧
  LiveTables s.mem btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase

/-- The record pointer supplied by Step names the original opcode byte. -/
theorem AtOpcode.byte {sp g : Word} (h : AtOpcode heap sp vm ra g op s) :
    readLE s.mem (s.regs 11) 1 = op.toBitVec.zeroExtend 64 := by
  obtain ⟨⟨_, _, _, _, _, recordPtr, _⟩, tables⟩ := h
  rw [recordPtr, readByte, (tables.2 op).1]

/-- The caller's invocation on the returned engine reaches executeOpcode
with the first opcode of the nonempty width-one locking script when
the unlocking script is empty. -/
theorem firstOpcode (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (size : r 11 = word pk.length) (pos : 0 < pk.length) (limit : pk.length ≤ 10000)
    (ra : Word) :
    CheckedArrives p (invoke s ra) (AtOpcode s.mem (base old) vm ra (r 27) pk[0]) := by
  obtain ⟨t, path, req⟩ := firstNext ret env images ctx stack free apart ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have data := returnedFrame success
  obtain ⟨before, u, run, _, last, token⟩ :=
    req.run success env ctx free clear size pos limit
  have trace := path.trans (run.tail last)
  have step := images.method.after data.kept
  have mapped := CheckedTrace.mapped trace step.1 step.2.1.2
  have layout := ctx.access.layout
  obtain ⟨v, call, reached⟩ := token.call mapped step.2.1 (region layout.read env.read)
    (aligned layout.read layout.aligned) data.engine.1.2.1 data.engine.2.2.1 (separate clear).1
  obtain ⟨_, _, _, _, mem, result⟩ := token
  have same : v.mem = u.mem := reached.2.2.2.2.2.2.2.2.2
  refine ⟨v, trace.trans call, ?_, ?_⟩
  · rw [mem] at reached
    exact reached
  rw [same]
  exact result.2.2.1

end BtcLean.Impl.ISA.RV64.Execute
