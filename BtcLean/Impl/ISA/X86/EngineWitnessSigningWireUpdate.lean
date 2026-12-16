import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWritten

/-!
  # The x86-64 input writer through the first hash call

  Checked claims:
  * For each active index both checked calls precede the measured transaction ID write.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- A transaction ID transmission includes both checked calls, the exact
measured SHA request and its response on the same active input. -/
def InputHashUpdate (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (scratch : Memory) (s v : State) : Prop :=
  ∃ inv : InputInvocation tx i hash sig method ptr q n s,
    ∃ t u, CheckedTrace (hashAccess inv.held.ctx.space.outputs.grant) s t ∧
      ∃ point : PointInvocation tx i hash sig method ptr q n t,
        CheckedTrace (hashAccess point.held.ctx.space.outputs.grant) t u ∧
        ∃ call : WireHashCall tx i hash sig method ptr q n u,
          ShaWriteRequest (hashAccess call.held.ctx.space.outputs.grant)
            (btcdAMD64WriteOutPointBufBase + 66) (SerializerInputs.bytes call.held.ctx.effective n)
            call.held.item.prevout.txid.val u ∧
          ShaWriteGrant scratch (btcdAMD64WriteOutPointBufBase + 66)
            (SerializerInputs.bytes call.held.ctx.effective n)
            call.held.item.prevout.txid.val u v

/-- The first 32 bytes of each effective row reach the SHA writer
through the actual helper and method calls. -/
theorem InputInvocation.transmitHash (inv : InputInvocation tx i hash sig method ptr q n s)
    (scratch : Memory) :
    ∃ v, InputHashUpdate tx i hash sig method ptr q n scratch s v ∧
      HashWritten tx i hash sig method ptr q n v := by
  obtain ⟨t, start, point⟩ := inv.enter
  obtain ⟨u, forward, call⟩ := point.hashCall
  obtain ⟨v, reply, result⟩ := call.write scratch
  exact ⟨v, ⟨inv, t, u, start, point, forward, call, call.request, reply⟩, result⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
