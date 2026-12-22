import BtcLean.Impl.ISA.X86.EngineWitnessFlagSignerDigest

/-!
  # The x86-64 signing digest return

  Both sum replies remain linked to the observed writer, the
  original signer and the digest returned to the verifier.

  Checked claims:
  * The selected sum replies supply the digest at the observed return.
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

/-- Both sum replies remain linked to the observed writer, the
original signer and the digest returned to the verifier. -/
def DigestSelected (sample : Memory) (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (u v c : State) : Prop :=
  let code := keyHashCode hash signature.data
  let prior := Sighash.legacyPreimage code tx.body i method.toUInt32
  ∃ space : TxCopy.Buffers permissions tx.body,
    let access := hashAccess space.outputs.grant
    ∃ s, X86.CheckedTrace access v s ∧ WireSumRequest access prior s ∧
      s.fsBase = v.fsBase ∧ Scan.Framed v.mem s.mem driverSP 8 ∧
      ∃ t k, WireSumGrant access sample prior s t ∧
        X86.CheckedTrace access t k ∧ SecondCall access prior k ∧
        k.fsBase = t.fsBase ∧ Scan.Framed t.mem k.mem driverSP 8 ∧
        ∃ h d e l, SecondGrant access sample prior k h ∧ DriverHeld h.mem ∧
          PatternCode h.mem ∧ X86.CheckedTrace access h d ∧ X86.Returns access d (· = e) ∧
          DriverReturned h e ∧ PatternCode e.mem ∧ X86.CheckedTrace access e l ∧
          X86.Returns access l (· = c) ∧ SignerReturned u e c ∧
          ShaReply.argument c.mem (c.regs 0) (c.regs 3) =
            (Sighash.legacy code tx i method.toUInt32).bytes

/-- The selected sum replies supply the digest at the observed return. -/
theorem DigestThrough.select (sample : Memory)
    {next : State → Prop}
    (run : DigestThrough tx i hash signature method u v next) :
    ∃ c, DigestSelected sample tx i hash signature method u v c ∧ next c := by
  obtain ⟨space, s, h1, h2, h3, h4, more1⟩ := run
  obtain ⟨t, k, h5, h6, h7, h8, h9, more2⟩ := more1 sample
  obtain ⟨h, d, e, l, c, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, post⟩ := more2
    sample
  exact ⟨c, ⟨space, s, h1, h2, h3, h4, t, k, h5, h6, h7, h8, h9, h, d, e, l, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20⟩, post⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
