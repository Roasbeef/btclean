import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireAmountRequest

/-!
  # The measured SHA response for an x86-64 output amount

  Checked claims:
  * The attained call writes all eight bytes under a separate private stack.
  * The digest and output caller agree on the same edited output.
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

/-- The x86-64 output helper after its first successful SHA response. -/
structure AmountWritten (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (v : State) : Prop where
  /-- The output selected by the loop remains active. -/
  held : OutputHeld tx i hash sig method ptr q n v.mem
  /-- The measured amount has been appended to the previous stream. -/
  live : OutputLive tx i hash sig method ptr q n
    (SerializerOutputs.bytes held.ctx.effective n ++ Codec.encode held.item.value) v.mem
  /-- Execution resumes at the actual error test. -/
  pc : v.pc = btcdAMD64WriteTxOutBufBase + 109
  /-- The restored caller retains the segment and zero vector. -/
  caller : v.regs 4 = wireOutputSP ∧ v.regs 14 = 0x6000 ∧ v.fsBase = q.fsBase ∧
    v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- BP still selects the output caller immediately below the saved link. -/
  bp : v.regs 5 = wireOutputSP + 72
  /-- The full amount was consumed with a nil error pair. -/
  result : v.regs 0 = 8 ∧ v.regs 3 = 0 ∧ v.regs 1 = 0

/-- The measured transfer and SHA reply share the entered helper state,
the prior bytes, the selected row and the actual return PC. -/
def AmountUpdate (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (scratch : Memory) (s v : State) : Prop :=
  ∃ inv : OutputInvocation tx i hash sig method ptr q n s,
    let before := SerializerOutputs.bytes inv.held.ctx.effective n
    let amount := Codec.encode inv.held.item.value
    ∃ u, CheckedTrace (hashAccess inv.held.ctx.space.outputs.grant) s u ∧
      AmountCall tx i hash sig method ptr q n before u ∧
      ShaWriteRequest (hashAccess inv.held.ctx.space.outputs.grant)
        (btcdAMD64WriteTxOutBufBase + 109) before amount u ∧
      ShaWriteGrant scratch (btcdAMD64WriteTxOutBufBase + 109) before amount u v

/-- Every private scratch choice at the reached write returns to the
caller with the complete little-endian amount in SHA. -/
theorem OutputInvocation.transmitAmount (inv : OutputInvocation tx i hash sig method ptr q n s)
    (scratch : Memory) :
    ∃ v, AmountUpdate tx i hash sig method ptr q n scratch s v ∧
      AmountWritten tx i hash sig method ptr q n v := by
  obtain ⟨u, steps, sent⟩ := inv.send
  have request := sent.request (size := inv.held.ctx.size)
  obtain ⟨v, reply⟩ := request.grant scratch
  obtain ⟨top, gor, seg, low, high⟩ := sent.caller
  obtain ⟨sp, bp, g, fs, lo, hi⟩ := reply.caller
  have frame := wireKept (reply.effect top sent.args.1) (by decide) (by decide)
    (by decide : (wireOutputSP - 8).toNat + 40 ≤ (wireOutputSP + 72).toNat)
  rw [top, BitVec.sub_add_cancel] at sp
  have held := sent.live.held.after frame (by decide)
  refine ⟨v, ⟨inv, u, steps, sent, request, reply⟩, held,
    ⟨held, sent.live.ready.append reply top sent.args.1 (by decide) (by decide),
      sent.live.slots.keep frame le_rfl⟩, reply.pc,
    ⟨sp, g.trans gor, fs.trans seg, lo.trans low, hi.trans high⟩, bp.trans sent.bp,
    ?_, reply.result.2⟩
  exact reply.result.1.trans sent.args.2.2.1

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
