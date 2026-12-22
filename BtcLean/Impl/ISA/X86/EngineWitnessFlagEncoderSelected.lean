import BtcLean.Impl.ISA.X86.EngineWitnessFlagBody

/-!
  # The x86-64 serializer body entry

  The receive and scratch grants come from the chosen image.
  Their checked continuation reaches the recorded body entry.

  Checked claims:
  * The selected serializer reaches its checked body with the same writer.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- The receive and scratch grants come from the chosen image.
Their checked continuation reaches the recorded body entry. -/
def EncoderSelected (sample : Memory) (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (u x r g q : State) : Prop :=
  ∃ k, ReceiveAt method r k ∧ ∃ h p, Received sample k h ∧ ScratchCall h p ∧
    ScratchGrant sample p g ∧ ScratchAt method k g ∧
      SerializerAt tx i hash signature.data method (u.regs 0) x g q ∧
      TxCopy.Buffers permissions tx.body

/-- The selected serializer reaches its checked body with the same writer. -/
theorem EncoderThrough.select (sample : Memory) {x r : State}
    {next : State → State → State → Prop}
    (run : EncoderThrough tx i hash signature method u x r next) :
    ∃ g q, EncoderSelected sample tx i hash signature method u x r g q ∧ next x g q := by
  obtain ⟨k, h1, more1⟩ := run
  obtain ⟨h, p, h2, h3, more2⟩ := more1 sample
  obtain ⟨g, q, h4, h5, h6, h7, post⟩ := more2 sample
  exact ⟨g, q, ⟨k, h1, h, p, h2, h3, h4, h5, h6, h7⟩, post⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
