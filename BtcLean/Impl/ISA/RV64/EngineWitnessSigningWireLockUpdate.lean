import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireLockReturn

/-!
  # The last checked RV64 base encoding update

  Checked claims:
  * The count and witness tests precede the final four-byte call.
  * Each private scratch choice yields the same complete encoding.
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

/-- The actual output exit, checked call, independent SHA effect
and checked caller return describe the final transaction update. -/
def BodyUpdate (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (scratch : Memory) (s v : State) : Prop :=
  OutputsComplete baseMem tx i h sig method ptr s ∧
    ∃ u t, CheckedTrace permissions s u ∧ ∃ state : LockCall baseMem tx i h sig method ptr u,
      let bytes :=
        SerializerOutputs.bytes state.ctx.effective state.ctx.effective.outputs.val.length
      let link := btcdRV64TxEncodeBodyBase + 548
      ShaWriteRequest link bytes (Codec.encode tx.body.lockTime) u ∧
      ShaWriteGrant scratch link bytes (Codec.encode tx.body.lockTime) u t ∧
      CheckedTrace permissions t v

/-- Once both counted vectors are complete, the actual lock time
closes the independently encoded body on every private stack. -/
theorem OutputsComplete.transmit (done : OutputsComplete baseMem tx i h sig method ptr s)
    (scratch : Memory) :
    ∃ v, BodyUpdate baseMem tx i h sig method ptr scratch s v
      ∧ BodyReturned baseMem tx i h sig method ptr v := by
  obtain ⟨u, trace, state⟩ := done.lockCall
  have req := state.call.request state.ready (by decide) (by decide) (by decide) state.ctx.lockRoom
  obtain ⟨t, reply⟩ := req.grant scratch
  obtain ⟨v, back, result⟩ := state.finish reply
  exact ⟨v, ⟨done, u, t, trace, state, req, reply, back⟩, result⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
