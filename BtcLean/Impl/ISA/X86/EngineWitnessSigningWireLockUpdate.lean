import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireLockReturn

/-!
  # The x86-64 transaction body return

  Checked claims:
  * The last SHA response and checked return complete one reached encoder invocation.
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

/-- The reached output exit, call and SHA response precede the actual
return to the outer serializer. -/
def BodyUpdate (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (scratch : Memory) (s z : State) : Prop :=
  ∃ done : OutputsComplete tx i hash sig method ptr q s, ∃ u v,
    CheckedTrace (hashAccess done.ctx.space.outputs.grant) s u ∧
    ∃ call : LockCall tx i hash sig method ptr q u,
      let link := btcdAMD64TxEncodeBodyBase + 771
      let prior := SerializerOutputs.bytes call.ctx.effective call.ctx.effective.outputs.val.length
      ShaWriteRequest (hashAccess call.ctx.space.outputs.grant)
        link prior (Codec.encode tx.body.lockTime) u ∧
      ShaWriteGrant scratch link prior (Codec.encode tx.body.lockTime) u v ∧
      Returns (hashAccess call.ctx.space.outputs.grant) v (· = z)

/-- Every chosen private stack admits the final lock-time update and
a checked return to the caller with all body bytes in the receiver. -/
theorem OutputsComplete.transmit (done : OutputsComplete tx i hash sig method ptr q s)
    (pool : PoolImages q.mem) (scratch : Memory) :
    ∃ z, BodyUpdate tx i hash sig method ptr q scratch s z ∧
      BodyReturned tx i hash sig method ptr q z := by
  obtain ⟨u, path, call⟩ := done.lockCall
  have req := call.request
  obtain ⟨v, reply⟩ := req.grant scratch
  obtain ⟨z, ret, state⟩ := (call.written reply).exit pool
  exact ⟨z, ⟨done, u, v, path, call, req, reply, ret⟩, state⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
