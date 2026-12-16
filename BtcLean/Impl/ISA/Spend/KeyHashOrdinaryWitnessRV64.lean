import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryExecuteRV64

/-!
  # An instantiated RV64 signing path

  Checked claims:
  * Private stacks filled with zero witness both array loops and the actual signing return.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine

variable {method : UInt8} {verdict : Bool}

/-- Four independent empty stacks supply an actual output copy. -/
theorem RVOutputThrough.witness
    {next : Word → State → State → Prop}
    (run : RVOutputThrough tx i input hash signature key method verdict next)
    (passed : keyParses key.data = true) : ∃ ptr c y, next ptr c y := by
  let scratch : Memory := fun _ => 0
  unfold RVOutputThrough RVInputThrough RVCloneThrough at run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tables⟩ :=
    RVHashThrough.witness run passed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, rest⟩ := tables scratch scratch scratch scratch
  exact ⟨_, _, _, rest⟩

/-- The same choices reach an actual transaction serializer entry. -/
theorem RVBodyThrough.witness
    {next : Word → State → State → State → State → Prop}
    (run : RVBodyThrough tx i input hash signature key method verdict next)
    (passed : keyParses key.data = true) : ∃ ptr w b x d, next ptr w b x d := by
  let scratch : Memory := fun _ => 0
  unfold RVBodyThrough RVScratchThrough RVReceiveThrough RVPoolThrough RVEncoderThrough
    RVCallbackThrough RVTableThrough RVResetThrough RVHashStateThrough RVWriterThrough
    RVBufferThrough RVInputSliceThrough RVSequencesThrough RVBlankedThrough
    RVModeThrough RVScriptsThrough at run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, result⟩ :=
    RVOutputThrough.witness run passed
  obtain ⟨_, _, _, _, _, _, _, _, receiver⟩ := result scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, table⟩ := receiver scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, receive⟩ := table scratch
  obtain ⟨_, _, _, _, buf⟩ := receive scratch
  obtain ⟨_, _, _, _, _, rest⟩ := buf scratch
  exact ⟨_, _, _, _, _, rest⟩

/-- Zero for each per-field private stack witnesses both entire
vectors, including every record of a multi-input transaction. -/
theorem RVBodyWrittenThrough.witness
    {next : Word → State → State → State → State → State → Prop}
    (run : RVBodyWrittenThrough tx i input hash signature key method verdict next)
    (passed : keyParses key.data = true) : ∃ ptr w b x d v, next ptr w b x d v := by
  let scratch : Memory := fun _ => 0
  unfold RVBodyWrittenThrough RVOutputsWrittenThrough RVOutputWriterThrough
    RVOutputCountThrough RVInputsWrittenThrough RVCountWrittenThrough RVInputCountThrough
    RVVersionWrittenThrough RVVersionThrough at run
  obtain ⟨_, _, _, _, _, _, _, _, version⟩ := RVBodyThrough.witness run passed
  obtain ⟨_, _, _, _, _, _, _, count⟩ := version scratch
  obtain ⟨_, _, _, _, _, _, _, inputs⟩ := count scratch
  obtain ⟨_, _, _, outCount⟩ := inputs (fun _ _ => scratch)
  obtain ⟨_, _, _, _, _, outputs⟩ := outCount scratch
  obtain ⟨_, _, _, lock⟩ := outputs (fun _ _ => scratch)
  obtain ⟨_, _, _, rest⟩ := lock scratch
  exact ⟨_, _, _, _, _, _, rest⟩

/-- The actual driver and signer returns reach the same verifier
continuation after the serialized message has been hashed twice. -/
theorem RVSignerThrough.witness
    {next : Word → State → State → State → State → State → Prop}
    (run : RVSignerThrough tx i input hash signature key method verdict next)
    (passed : keyParses key.data = true) :
    ∃ ptr w b x d v z c, DriverReturned x.mem v z ∧ SignerReturned x.mem z c ∧
      next ptr w b x d c := by
  let scratch : Memory := fun _ => 0
  unfold RVSignerThrough RVDriverThrough RVSecondThrough RVSumThrough RVMessageThrough
    RVTagWriterThrough RVTagMethodThrough RVTagBufferThrough RVTagCallThrough RVReleasedThrough
    RVDeferThrough at run
  obtain ⟨ptr, w, b, x, d, _, _, _, _, _, send⟩ := RVBodyWrittenThrough.witness run passed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tag⟩ := send scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, word⟩ := tag scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, sum⟩ := word scratch
  obtain ⟨_, _, _, _, _, _, digest⟩ := sum scratch
  obtain ⟨v, _, _, z, state, c, returned, rest⟩ := digest scratch
  exact ⟨ptr, w, b, x, d, v, z, c, state, returned, rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
