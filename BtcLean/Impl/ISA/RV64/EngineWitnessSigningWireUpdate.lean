import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireWritten

/-!
  # The complete RV64 transaction ID update for one input

  Checked claims:
  * Each active input reaches both checked calls.
  * A measured writer request and its exact reply determine the new prefix.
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

/-- One identifier transmission includes both checked calls, the actual
permission of the measured slice, and the matching SHA reply. -/
def InputHashUpdate (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (scratch : Memory) (s v : State) : Prop :=
  ∃ inv : InputInvocation baseMem tx i h sig method ptr n s,
    ∃ t u, CheckedTrace inv.held.ctx.space.outputs.grant s t ∧
      ∃ point : PointInvocation baseMem tx i h sig method ptr n t,
        CheckedTrace point.held.ctx.space.outputs.grant t u ∧
        ∃ call : WireHashCall baseMem tx i h sig method ptr n u,
          ShaWriteRequest (btcdRV64WriteOutPointBufBase + 92)
            (SerializerInputs.bytes call.held.ctx.effective n) call.held.item.prevout.txid.val u
            call.held.ctx.space.outputs.grant ∧
          ShaWriteGrant scratch (btcdRV64WriteOutPointBufBase + 92)
            (SerializerInputs.bytes call.held.ctx.effective n) call.held.item.prevout.txid.val u v

/-- The first 32 bytes of any active input reach the actual SHA
service and leave the receiver ready for the outpoint index. -/
theorem InputInvocation.transmitHash (inv : InputInvocation baseMem tx i h sig method ptr n s)
    (scratch : Memory) :
    ∃ v, InputHashUpdate baseMem tx i h sig method ptr n scratch s v ∧
      HashWritten baseMem tx i h sig method ptr n v := by
  obtain ⟨t, start, point⟩ := inv.enter
  obtain ⟨u, forward, call⟩ := point.hashCall
  obtain ⟨v, reply, result⟩ := call.write scratch
  exact ⟨v, ⟨inv, t, u, start, point, forward, call, call.request, reply⟩, result⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
