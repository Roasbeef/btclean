import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSequenceExit

/-!
  # Sending the last RV64 input field

  Checked claims:
  * The complete sequence update uses the measured row and length.
  * The reached return points at the outer cursor check.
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

/-- The last update checks the sequence stores, the actual method call
and its exact response, then the input epilogue. -/
def InputSequenceUpdate (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (scratch : Memory) (v z : State) : Prop :=
  ∃ port : InputPort baseMem tx i h sig method ptr n prior 116 v,
    let data := Codec.encode port.held.item.sequence
    let link := btcdRV64WriteTxInBufBase + 180
    ∃ u t, CheckedTrace port.held.ctx.space.outputs.grant v u ∧
      SequenceCall baseMem tx i h sig method ptr n prior u ∧ ShaWriteRequest link prior data u ∧
      ShaWriteGrant scratch link prior data u t ∧ CheckedTrace permissions t z

/-- The sequence of any active input fits after the measured script.
The caller resumes with the exact four bytes appended. -/
theorem InputPort.transmitSequence (port : InputPort baseMem tx i h sig method ptr n prior 116 v)
    (room : prior.length + 4 < 2 ^ 64) (scratch : Memory) :
    ∃ z, InputSequenceUpdate baseMem tx i h sig method ptr n prior scratch v z ∧
      InputReturned baseMem tx i h sig method ptr n
        (prior ++ Codec.encode port.held.item.sequence) z := by
  obtain ⟨u, trace, res⟩ := port.sequenceCall
  have req := res.call.request res.ready (by decide) (by decide) (by decide) room
  obtain ⟨t, grant⟩ := req.grant scratch
  obtain ⟨z, run, done⟩ := res.exit grant
  exact ⟨z, ⟨port, u, t, trace, res, req, grant, run⟩, done⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
