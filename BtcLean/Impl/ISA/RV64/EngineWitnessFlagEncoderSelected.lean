import BtcLean.Impl.ISA.RV64.EngineWitnessFlagBody

/-!
  # The RV64 serializer body entry

  The receive and scratch grants come from the chosen image.
  Their checked continuation reaches the recorded body entry.

  Checked claims:
  * The selected serializer reaches its checked body with the same writer.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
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
      SerializerBody x.mem tx i hash signature.data method (u.regs 10) g q

/-- The selected serializer reaches its checked body with the same writer. -/
theorem EncoderThrough.select (sample : Memory) {x r : State}
    {next : State → State → State → Prop}
    (run : EncoderThrough tx i hash signature method u x r next) :
    ∃ g q, EncoderSelected sample tx i hash signature method u x r g q ∧ next x g q := by
  obtain ⟨k, h1, more1⟩ := run
  obtain ⟨h, p, h2, h3, more2⟩ := more1 sample
  obtain ⟨g, q, h4, h5, h6, post⟩ := more2 sample
  exact ⟨g, q, ⟨k, h1, h, p, h2, h3, h4, h5, h6⟩, post⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
