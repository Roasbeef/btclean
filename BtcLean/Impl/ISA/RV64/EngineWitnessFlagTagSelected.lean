import BtcLean.Impl.ISA.RV64.EngineWitnessFlagTag

/-!
  # The RV64 method word write

  The observed encoder exit carries the method byte into the
  checked write at the end of the signing message.

  Checked claims:
  * The selected tag grant reaches the complete legacy preimage.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script
open BtcLean.Serialize
set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- The observed encoder exit carries the method byte into the
checked write at the end of the signing message. -/
def TagSelected (sample : Memory) (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (x z v : State) : Prop :=
  ∃ size : hash.length = 20,
    let body := LegacySigning.modified tx.body i
      (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
    let prior := Codec.encode body
    let link := btcdRV64BinaryWriteBase + 134
    ∃ s, RV64.CheckedTrace permissions z s ∧ ReleaseRequest x.mem method prior s ∧
      ∃ d e f k, Sent sample s d ∧ RV64.CheckedTrace permissions d e ∧
        EncoderReturned x.mem method prior e ∧
        RV64.CheckedTrace permissions e f ∧ TagEntry x.mem method prior f ∧
        RV64.CheckedTrace permissions f k ∧ k.regs 11 = readLE f.mem (f.regs 14) 8 ∧
        TagRequest x.mem method prior k ∧
        ∃ g h t, TagGrant sample k g ∧ TagReady x.mem method prior g ∧
          RV64.CheckedTrace permissions g h ∧ TagMethod x.mem method prior h ∧
          RV64.CheckedTrace permissions h t ∧ TagWriter x.mem method prior t ∧
          ShaWriteRequest link prior (Codec.encode method.toUInt32) t ∧
          ∃ p, ShaWriteGrant sample link prior (Codec.encode method.toUInt32) t p ∧
            RV64.CheckedTrace permissions p v ∧
            MessageReady x.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
              tx.body i method.toUInt32) v

/-- The selected tag grant reaches the complete legacy preimage. -/
theorem TagThrough.select (sample : Memory) {x z : State}
    {next : State → Prop}
    (run : TagThrough tx i hash signature method x z next) :
    ∃ v, TagSelected sample tx i hash signature method x z v ∧ next v := by
  obtain ⟨size, s, h1, h2, more1⟩ := run
  obtain ⟨d, e, f, k, h3, h4, h5, h6, h7, h8, h9, h10, more2⟩ := more1 sample
  obtain ⟨g, h, t, h11, h12, h13, h14, h15, h16, h17, more3⟩ := more2 sample
  obtain ⟨p, v, h18, h19, h20, post⟩ := more3 sample
  exact ⟨v, ⟨size, s, h1, h2, d, e, f, k, h3, h4, h5, h6, h7, h8, h9, h10, g, h, t, h11, h12,
    h13, h14, h15, h16, h17, p, h18, h19, h20⟩, post⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
