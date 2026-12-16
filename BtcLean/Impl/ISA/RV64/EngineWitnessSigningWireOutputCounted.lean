import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputPrefix

/-!
  # The RV64 output script length return

  Checked claims:
  * The live row supplies its measured script length to the count writer.
  * The stream includes precisely that length after the amount.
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

/-- The sender follows the checked output script call with the checked
counted-byte prologue and the actual CompactSize write and return. -/
def OutputLengthUpdate (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (scratch : Memory) (w v : State) : Prop :=
  ∃ port : AmountWritten baseMem tx i h sig method ptr n w,
    ∃ s u, CheckedTrace port.held.ctx.space.outputs.grant w s ∧
      OutputScriptCall baseMem tx i h sig method ptr n
        (SerializerOutputs.bytes port.held.ctx.effective n ++ Codec.encode port.held.item.value) s ∧
      CheckedTrace permissions s u ∧
      WireCountUpdate scratch
        (SerializerOutputs.bytes port.held.ctx.effective n ++ Codec.encode port.held.item.value)
        wireLengthSP (btcdRV64WriteVarBytesBufBase + 86)
        port.held.item.scriptPubKey.code.val.length u v

/-- The output-script prefix has reached the stream. The actual
length return retains the saved script and all earlier links. -/
structure OutputCounted (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (v : State) : Prop where
  /-- The effective row is still active. -/
  held : OutputHeld baseMem tx i h sig method ptr n v.mem
  /-- The actual amount and original script length follow the output prefix. -/
  live : OutputVariableLive baseMem tx i h sig method ptr n
    (SerializerOutputs.bytes held.ctx.effective n ++ Codec.encode held.item.value ++
      CompactSize.encode (UInt64.ofNat held.item.scriptPubKey.code.val.length)) v.mem
  /-- The counted-byte frame and thread survive. -/
  caller : v.regs 2 = wireVariableSP ∧ v.regs 27 = 0x6000
  /-- The real link reaches the error test with both words nil. -/
  returned : v.pc = btcdRV64WriteVarBytesBufBase + 86 ∧ v.regs 10 = 0 ∧ v.regs 11 = 0

/-- The measured script count follows this output's amount in the same
stream for every private scratch choice. -/
theorem AmountWritten.transmitLength (port : AmountWritten baseMem tx i h sig method ptr n w)
    (scratch : Memory) :
    ∃ v, OutputLengthUpdate baseMem tx i h sig method ptr n scratch w v ∧
      OutputCounted baseMem tx i h sig method ptr n v := by
  obtain ⟨s, call, inv⟩ := port.scriptCall
  obtain ⟨u, jump, live, entry⟩ := inv.prefixCall
  obtain ⟨v, run⟩ := entry.transmit live.ready port.held.prefixRoom scratch
  obtain ⟨pc, stack, g, ok⟩ := run.returned
  have next := live.counted run
  exact ⟨v, ⟨port, s, u, call, inv, jump, run⟩, next.held, next, ⟨stack, g⟩, pc, ok⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
