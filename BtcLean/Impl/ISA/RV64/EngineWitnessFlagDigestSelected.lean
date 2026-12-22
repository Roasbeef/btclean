import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSignerDigest

/-!
  # The RV64 signing digest return

  Both sum replies remain linked to the observed writer, the
  original signer and the digest returned to the verifier.

  Checked claims:
  * The selected sum replies supply the digest at the observed return.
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

/-- Both sum replies remain linked to the observed writer, the
original signer and the digest returned to the verifier. -/
def DigestSelected (sample : Memory) (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (u x v c : State) : Prop :=
  let code := keyHashCode hash signature.data
  let prior := Sighash.legacyPreimage code tx.body i method.toUInt32
  ∃ s, RV64.CheckedTrace permissions v s ∧ WireSumRequest x.mem prior s ∧ s.mem = v.mem ∧
    ∃ t k, WireSumGrant x.mem sample prior s t ∧
      RV64.CheckedTrace permissions t k ∧ SecondCall x.mem prior k ∧ k.mem = t.mem ∧
      ∃ h z, SecondGrant x.mem sample prior k h ∧ DriverHeld x.mem h.mem ∧
        DriverReturned x.mem h z ∧ SignerReturned x.mem z c ∧
        VerifierDigest u c (Sighash.legacy code tx i method.toUInt32).bytes

/-- The selected sum replies supply the digest at the observed return. -/
theorem DigestThrough.select (sample : Memory) {x : State}
    {next : State → Prop}
    (run : DigestThrough tx i hash signature method u x v next) :
    ∃ c, DigestSelected sample tx i hash signature method u x v c ∧ next c := by
  obtain ⟨s, h1, h2, h3, more1⟩ := run
  obtain ⟨t, k, h4, h5, h6, h7, more2⟩ := more1 sample
  obtain ⟨h, z, c, h8, h9, h10, h11, h12, post⟩ := more2 sample
  exact ⟨c, ⟨s, h1, h2, h3, t, k, h4, h5, h6, h7, h, z, h8, h9, h10, h11, h12⟩, post⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
