import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryExecuteX86
import BtcLean.Impl.ISA.Spend.KeyHashLegacyWitnessX86

/-!
  # Concrete x86-64 body entry on ordinary signing

  Checked claims:
  * Zero private scratch witnesses the edits and both serialized vectors.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old window)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8} {verdict : Bool}

/-- Zero private stacks witness the edited input table. -/
theorem XInputSliceThrough.witness
    {next : Word → X86.State → X86.State → X86.State → X86.State → Prop}
    (run : XInputSliceThrough tx i input hash signature key method verdict next)
    (passed : keyParses key.data = true) :
    ∃ ptr a b z q, next ptr a b z q := by
  let scratch : Memory := fun _ => 0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, tables⟩ :=
    XHashThrough.witness run passed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, working⟩ :=
    tables scratch scratch scratch scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, result⟩ :=
    working
  exact ⟨_, _, _, _, _, result⟩

/-- Zero private stacks witness the serializer entry. -/
theorem XBodyThrough.witness
    {next : Word → X86.State → X86.State → X86.State → X86.State → Prop}
    (run : XBodyThrough tx i input hash signature key method verdict next)
    (passed : keyParses key.data = true) :
    ∃ ptr a b z q, next ptr a b z q := by
  let scratch : Memory := fun _ => 0
  unfold XBodyThrough XScratchThrough XReceiveThrough XPoolThrough XEncoderThrough
    XCallbackThrough XTableThrough XAssertionThrough XResetThrough XHashStateThrough
    XWriterThrough XBufferThrough at run
  obtain ⟨_, _, _, _, _, _, _, _, result⟩ := XInputSliceThrough.witness run passed
  obtain ⟨_, _, _, _, _, _, _, _, receiver⟩ := result scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, table⟩ := receiver scratch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, receive⟩ := table scratch
  obtain ⟨_, _, _, _, buf⟩ := receive scratch
  obtain ⟨_, _, _, _, _, _, version⟩ := buf scratch
  exact ⟨_, _, _, _, _, version⟩

/-- Zero private stacks witness both completed vectors. -/
theorem XBodyWrittenThrough.witness
    {next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (run : XBodyWrittenThrough tx i input hash signature key method verdict next)
    (passed : keyParses key.data = true) :
    ∃ ptr a b z q s, next ptr a b z q s := by
  let scratch : Memory := fun _ => 0
  unfold XBodyWrittenThrough XOutputsWrittenThrough XOutputWriterThrough
    XOutputCountThrough XInputsWrittenThrough XCountWrittenThrough XInputCountThrough
    XWrittenThrough XVersionThrough at run
  obtain ⟨_, _, _, _, _, _, _, _, version⟩ := XBodyThrough.witness run passed
  obtain ⟨_, _, _, _, _, count⟩ := version scratch
  obtain ⟨_, _, _, _, _, _, _, inputs⟩ := count scratch
  obtain ⟨_, _, _, outCount⟩ := inputs (fun _ _ => scratch)
  obtain ⟨_, _, _, _, _, outputs⟩ := outCount scratch
  obtain ⟨_, _, _, lock⟩ := outputs (fun _ _ => scratch)
  obtain ⟨_, _, _, rest⟩ := lock scratch
  exact ⟨_, _, _, _, _, _, rest⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
