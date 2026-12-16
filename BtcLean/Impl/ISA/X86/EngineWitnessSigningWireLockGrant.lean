import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireLockCall

/-!
  # The measured x86-64 lock-time response

  Checked claims:
  * Four bytes fit after the entire signed output vector.
  * The actual method invocation meets the SHA service contract.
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

/-- The last call from the transaction body fits after the full prefix. -/
theorem LockCall.request (call : LockCall tx i hash sig method ptr q u) :
    ShaWriteRequest (hashAccess call.ctx.space.outputs.grant)
      (btcdAMD64TxEncodeBodyBase + 771)
      (SerializerOutputs.bytes call.ctx.effective call.ctx.effective.outputs.val.length)
      (Codec.encode tx.body.lockTime) u := by
  obtain ⟨obj, src, len, cap⟩ := call.args
  refine call.ready.request call.ctx.space call.pc.1 call.link call.caller.1 call.caller.2.1
    (by decide) (by decide) obj ?_ ?_ ?_ ?_ ?_ call.bytes ?_
  · rw [src, len]; exact cloneRead (CloneOutput.prior call.ctx.space) (by decide)
  · rw [len, cap]; decide
  · rw [src]; exact .inr (by decide)
  · rw [src, len]; decide
  · rw [src, len]; exact separate (by decide) (by decide) (by decide)
  have width : (Codec.encode tx.body.lockTime).length = 4 := encodeBitVecLE_length _ _
  rw [width]
  exact lt_of_le_of_lt (Nat.add_le_add_right (SerializerOutputs.bound (i := i)
    (sig := sig) (method := method.toUInt32) call.ctx.space.bounds call.ctx.size
    call.ctx.effective.outputs.val.length) 4) (by decide)

/-- The caller reaches its return block after the stream consumes the
full body. The receiver and outer caller remain available. -/
structure LockWritten (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q v : State) : Prop where
  /-- The transaction and both upper frame slots remain readable. -/
  ctx : WireBody tx i hash sig method ptr q v.mem
  /-- The stream holds the complete edited body. -/
  ready : WireWriter v.mem (Codec.encode ctx.effective)
  /-- The post-call registers match the last error transfer. -/
  pc : v.pc = btcdAMD64TxEncodeBodyBase + 771
  /-- The body stack is restored. -/
  caller : v.regs 4 = bodySP ∧ v.regs 14 = 0x6000 ∧ v.fsBase = q.fsBase ∧
    v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- The final SHA write reports success. -/
  result : v.regs 3 = 0 ∧ v.regs 1 = 0

/-- Under any reached reply, the method consumes exactly the lock time
and restores the body caller without changing the pending release. -/
theorem LockCall.written (call : LockCall tx i hash sig method ptr q u)
    (reply : ShaWriteGrant scratch (btcdAMD64TxEncodeBodyBase + 771)
      (SerializerOutputs.bytes call.ctx.effective call.ctx.effective.outputs.val.length)
      (Codec.encode tx.body.lockTime) u v) :
    LockWritten tx i hash sig method ptr q v := by
  obtain ⟨top, gor, seg, low, high⟩ := call.caller
  obtain ⟨sp, _, g, fs, lo, hi⟩ := reply.caller
  have frame := wireKept (reply.effect top call.args.1) (by decide) (by decide)
    (by decide : (bodySP - 8).toNat + 40 ≤ (bodySP + 79).toNat)
  rw [top, BitVec.sub_add_cancel] at sp
  refine ⟨call.ctx.after frame (by decide) (frame.upper le_rfl (by decide)), ?_, reply.pc,
    ⟨sp, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩, reply.result.2⟩
  change WireWriter v.mem (Codec.encode call.ctx.effective)
  rw [← SerializerOutputs.complete]
  exact call.ready.append reply top call.args.1 (by decide) (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
