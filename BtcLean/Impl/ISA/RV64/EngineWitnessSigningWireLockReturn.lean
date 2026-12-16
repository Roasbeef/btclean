import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireLockCall

/-!
  # The RV64 body returns to the encoder

  Checked claims:
  * The SHA response consumes the measured final word.
  * The body returns through +202 with the exact independent encoding.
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

/-- The base transaction writer has restored its caller with the
entire body in the stream and the deferred release still active. -/
structure BodyReturned (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (v : State) : Prop where
  /-- The working signing data and incoming links remain available. -/
  ctx : WireBody baseMem tx i h sig method ptr v.mem
  /-- The receiver holds the full independent transaction body encoding. -/
  ready : WireWriter v.mem (Codec.encode ctx.effective)
  /-- The restored link leads back to the serializer after the body call. -/
  pc : v.pc = btcdRV64TxEncodeBase + 202
  /-- The encoder frame and goroutine are restored. -/
  caller : v.regs 2 = serializerSP ∧ v.regs 27 = 0x6000
  /-- The entire encoding succeeded. -/
  result : v.regs 10 = 0 ∧ v.regs 11 = 0

/-- The last SHA reply and checked body epilogue recover the caller
with a complete version, inputs, outputs and lock time. -/
theorem LockCall.finish (state : LockCall baseMem tx i h sig method ptr u)
    (reply : ShaWriteGrant scratch (btcdRV64TxEncodeBodyBase + 548)
      (SerializerOutputs.bytes state.ctx.effective state.ctx.effective.outputs.val.length)
      (Codec.encode tx.body.lockTime) u t) :
    ∃ v, CheckedTrace permissions t v ∧ BodyReturned baseMem tx i h sig method ptr v := by
  have sp := state.call.caller.1
  have obj := state.call.args.1
  have ctx := state.ctx.written reply sp obj
  have ready := state.ready.afterWrite reply sp obj (by decide) (by decide)
  have img := SigningSerial.bodyMethod ready.linked
  have here := reply.caller.1.trans sp
  obtain ⟨v, trace, pc, stack, thread, ok, err, mem⟩ :=
    wireLockReturn (r := t.regs) (btcdRV64TxEncodeBase + 202) img.1 img.2.1
      (by rw [here]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [here]; simpa using ctx.saved.1) (by decide)
  rw [← reply.pc] at trace
  rw [here] at stack
  refine ⟨v, trace, mem.symm ▸ ctx, ?_, pc,
    ⟨stack, thread.trans (reply.caller.2.trans state.call.caller.2)⟩,
    ok.trans reply.result.2.1, err.trans reply.result.2.2⟩
  change WireWriter v.mem (Codec.encode state.ctx.effective)
  rw [mem, ← SerializerOutputs.complete]
  exact ready

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
