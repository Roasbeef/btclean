import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutpoint
import BtcLean.Impl.ISA.RV64.ExecuteWireVariableReturn

/-!
  # Recovering the RV64 signing script from the current row

  Checked claims:
  * The input writer uses the active record following the outpoint return.
  * All three measured slice words come from that record.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- Each edited input script has at most the original 25 locking bytes. -/
theorem InputHeld.scriptBound (held : InputHeld baseMem tx i h sig method ptr n m) :
    held.item.scriptSig.code.val.length ≤ 25 :=
  SerializerInputs.script (body := tx.body) (sig := sig) (i := i)
    (method := method.toUInt32) held.ctx.size held.active

/-- The live selected script pointer or the nil pointer of an omitted input. -/
def wireScriptAddress (i n : Nat) (method : UInt8) (ptr : Word) : Word :=
  if TxCopy.position i n method.toUInt32 = i then ptr else 0

/-- The selected script keeps capacity 25 through a possible deletion. -/
def wireScriptCapacity (i n : Nat) (method : UInt8) : Word :=
  if TxCopy.position i n method.toUInt32 = i then 25 else 0

/-- The input writer reaches the counted-byte helper with the edited script,
the original eight-byte scratch and the same SHA prefix. -/
structure ScriptInvocation (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (s : State) : Prop where
  /-- The copied input and signing data are live. -/
  held : InputHeld baseMem tx i h sig method ptr n s.mem
  /-- The digest holds the specified previous writes. -/
  ready : WireWriter s.mem prior
  /-- The caller still retains this row. -/
  input : WireInputSlots s.mem (TxCopy.row (TxCopy.position i n method.toUInt32))
  /-- The checked call enters the counted-byte helper. -/
  pc : s.pc = btcdRV64WriteVarBytesBufBase
  /-- The original return link reaches the sequence test. -/
  ret : s.regs 1 = btcdRV64WriteTxInBufBase + 116
  /-- Stack and thread identify the same input. -/
  caller : s.regs 2 = wireInputSP ∧ s.regs 27 = 0x6000
  /-- The writer and protocol come from the input helper's spills. -/
  writer : s.regs 10 = writerPtr ∧ s.regs 11 = hashPtr ∧ s.regs 12 = 0
  /-- Three live words identify the entire script argument. -/
  script : s.regs 13 = wireScriptAddress i n method ptr ∧
    s.regs 14 = word held.item.scriptSig.code.val.length ∧
    s.regs 15 = wireScriptCapacity i n method
  /-- The input helper passes on the same eight-byte scratch. -/
  bytes : s.regs 16 = buffer ∧ s.regs 17 = 8 ∧ s.regs 8 = 8

/-- The actual nil result at +80 leads to the measured effective
script and both reloaded slices in the counted-byte writer. -/
theorem InputPort.scriptCall (port : InputPort baseMem tx i h sig method ptr n prior 80 w) :
    ∃ s, CheckedTrace port.held.ctx.space.outputs.grant w s ∧
      ScriptInvocation baseMem tx i h sig method ptr n prior s := by
  have img := SigningSerial.inputMethod port.ready.linked
  have lift := CloneOutput.prior port.held.ctx.space
  have entry := port.held.ctx.indexed port.held.active
  obtain ⟨read, _, _, align⟩ := port.held.row
  obtain ⟨_, tab, obj, proto, row, buf, len, cap⟩ := port.input
  obtain ⟨s, run, loc, ret, top, thread, a, b, c, src, size, room, d, e, f, mem⟩ :=
    wireScriptCall (p := port.held.ctx.space.outputs.grant) img.1 img.2.1
      ((readable (by decide)).mono lift.2.1) (by decide)
      read align port.caller.1 port.result.1 row
  rw [← port.pc] at run
  rw [serializerWord w.mem (wireInputSP + 104), proto] at c
  refine ⟨s, run, mem.symm ▸ port.held, mem.symm ▸ port.ready, mem.symm ▸ port.input,
    loc, ret, ⟨top, thread.trans port.caller.2⟩, ⟨a.trans tab, b.trans obj, c⟩,
    ⟨src.trans entry.header.1, ?_, room.trans entry.header.2.2⟩, d.trans buf, e.trans len,
    f.trans cap⟩
  exact size.trans entry.fields.2.2.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
