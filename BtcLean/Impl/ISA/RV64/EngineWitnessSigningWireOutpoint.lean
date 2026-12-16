import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireIndexExit

/-!
  # The RV64 outpoint index and serializer continuation

  Checked claims:
  * The measured input supplies its output index to the real second call.
  * Every permitted SHA reply reaches the next input field.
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

/-- An index transmission checks the four stores, measured service
arguments, exact SHA response, and return to the input helper. -/
def InputIndexUpdate (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (scratch : Memory) (v w : State) : Prop :=
  ∃ res : HashWritten baseMem tx i h sig method ptr n v,
    let prior := SerializerInputs.bytes res.held.ctx.effective n ++ res.held.item.prevout.txid.val
    let value := res.held.item.prevout.vout
    let link := btcdRV64WriteOutPointBufBase + 156
    ∃ u t, CheckedTrace res.held.ctx.space.outputs.grant v u ∧
      WireWordCall wirePointSP link value u ∧ ShaWriteRequest link prior (Codec.encode value) u ∧
      ShaWriteGrant scratch link prior (Codec.encode value) u t ∧ CheckedTrace permissions t w

/-- Writing the measured index after a successful hash write reaches
the input writer with the entire outpoint in the digest receiver. -/
theorem HashWritten.transmitIndex (res : HashWritten baseMem tx i h sig method ptr n v)
    (scratch : Memory) :
    ∃ w, InputIndexUpdate baseMem tx i h sig method ptr n scratch v w ∧
      InputPort baseMem tx i h sig method ptr n res.held.outpoint 80 w := by
  obtain ⟨u, trace, call, live⟩ := res.send
  have req := call.request live.ready (by decide) (by decide) (by decide) (by
    rw [List.length_append, res.held.item.prevout.txid.property]
    have := res.held.room
    omega)
  obtain ⟨t, reply⟩ := req.grant scratch
  obtain ⟨w, run, port⟩ := live.exit call reply
  exact ⟨w, ⟨res, u, t, trace, call, req, reply, run⟩, port⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
