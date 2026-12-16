import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountWritten
import BtcLean.Impl.ISA.RV64.ExecuteWireOutputReturn

/-!
  # The counted RV64 output script argument

  Checked claims:
  * The amount return leads to the actual output script header.
  * The measured length equals the transmitted capacity.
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

/-- The output script, including a blank replacement, fits within the original pool. -/
theorem OutputHeld.scriptBound (held : OutputHeld baseMem tx i h sig method ptr n m) :
    held.item.scriptPubKey.code.val.length ≤ 2 ^ 20 :=
  SerializerOutputs.script (body := tx.body) (sig := sig) (i := i)
    (method := method.toUInt32) held.ctx.space.bounds held.ctx.size held.active

/-- A blanked row has a nil pointer. Every other row still names its
original locking script in the transaction fixture. -/
def outputSource (body : TxBody) (i n : Nat) (method : UInt8) : Word :=
  if n < TxCopy.blankCount i method.toUInt32 then 0 else TxFixture.outputScript body n

/-- The output writer reaches the counted-byte helper with the edited script,
the original eight-byte scratch and the same SHA prefix. -/
structure OutputScriptCall (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (s : State) : Prop where
  /-- The copied output and signing data are live. -/
  held : OutputHeld baseMem tx i h sig method ptr n s.mem
  /-- The digest holds the specified previous writes. -/
  ready : WireWriter s.mem prior
  /-- The caller still retains this row. -/
  output : OutputSlots s.mem (TxCopy.outputRow n)
  /-- The checked call enters the counted-byte helper. -/
  pc : s.pc = btcdRV64WriteVarBytesBufBase
  /-- The original return link reaches the output epilogue. -/
  ret : s.regs 1 = btcdRV64WriteTxOutBufBase + 216
  /-- Stack and thread identify the same output. -/
  caller : s.regs 2 = wireOutputSP ∧ s.regs 27 = 0x6000
  /-- The writer and protocol come from the output helper's spills. -/
  writer : s.regs 10 = writerPtr ∧ s.regs 11 = hashPtr ∧ s.regs 12 = 0
  /-- Three live words identify the entire script argument. -/
  script : s.regs 13 = outputSource tx.body i n method ∧
    s.regs 14 = word held.item.scriptPubKey.code.val.length ∧
    s.regs 15 = word held.item.scriptPubKey.code.val.length
  /-- The output helper passes on the same eight-byte scratch. -/
  bytes : s.regs 16 = buffer ∧ s.regs 17 = 8 ∧ s.regs 8 = 8

/-- The actual nil result at +168 leads to the measured effective
script and both reloaded slices in the counted-byte writer. -/
theorem AmountWritten.scriptCall (port : AmountWritten baseMem tx i h sig method ptr n w) :
    ∃ s, CheckedTrace port.held.ctx.space.outputs.grant w s ∧
      OutputScriptCall baseMem tx i h sig method ptr n
        (SerializerOutputs.bytes port.held.ctx.effective n ++
          Codec.encode port.held.item.value) s := by
  have img := SigningSerial.outputMethod port.live.ready.linked
  have lift := CloneOutput.prior port.held.ctx.space
  have entry := port.held.ctx.outputIndexed port.held.active
  obtain ⟨read, _, _, align⟩ := port.held.row
  obtain ⟨_, tab, obj, proto, row, buf, len, cap⟩ := port.live.slots
  obtain ⟨s, run, loc, ret, top, thread, a, b, c, src, size, room, d, e, f, mem⟩ :=
    outputScriptCall (p := port.held.ctx.space.outputs.grant) img.1 img.2.1
      ((readable (by decide)).mono lift.2.1) (by decide)
      read align port.caller.1 port.result.2.1 row
  rw [← port.pc] at run
  rw [serializerWord w.mem (wireOutputSP + 104), proto] at c
  refine ⟨s, run, mem.symm ▸ port.held, mem.symm ▸ port.live.ready, mem.symm ▸ port.live.slots,
    loc, ret, ⟨top, thread.trans port.caller.2⟩, ⟨a.trans tab, b.trans obj, c⟩,
    ⟨src.trans entry.pointer, ?_, room.trans (entry.capacity.trans entry.fields.2.1)⟩,
      d.trans buf, e.trans len, f.trans cap⟩
  exact size.trans entry.fields.2.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
