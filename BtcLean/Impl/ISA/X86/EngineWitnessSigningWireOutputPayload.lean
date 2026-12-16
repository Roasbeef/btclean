import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputSlice

/-!
  # Returning from the x86-64 output script write

  Checked claims:
  * The effective payload follows its own count, even for a zero-length script.
  * The actual two returns restore the outer frame at the output continuation.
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

/-- The payload call and two checked returns use the actual live
script header after the count response. -/
def OutputScriptUpdate (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (scratch : Memory) (s z : State) : Prop :=
  ∃ sent : OutputCounted tx i hash sig method ptr q n s, ∃ v,
    let payload := sent.held.item.scriptPubKey.code.val
    VariableUpdate sent.held.ctx.space.outputs.grant (btcdAMD64WriteTxOutBufBase + 183)
      (outputProgram tx.body i n method) (word payload.length) q.fsBase sent.held.amountBytes
      payload scratch s v ∧
    Returns (hashAccess sent.held.ctx.space.outputs.grant) v (· = z)

/-- The body encoder after completing one effective output. -/
structure OutputReturned (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (z : State) : Prop where
  /-- The original cursor, total count and table pointer can all be restored. -/
  held : OutputHeld tx i hash sig method ptr q n z.mem
  /-- The receiver contains one more complete output. -/
  ready : WireWriter z.mem (SerializerOutputs.bytes held.ctx.effective (n + 1))
  /-- The caller is reached through the measured return word. -/
  pc : z.pc = btcdAMD64TxEncodeBodyBase + 679
  /-- The stack, BP, thread and zero vector match the encoder. -/
  caller : z.regs 4 = bodySP ∧ z.regs 5 = bodySP + 112 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = q.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- Both error words are nil. -/
  result : z.regs 0 = 0 ∧ z.regs 3 = 0

/-- Every measured script supplies its actual bytes and returns to the
same output caller. The resulting stream holds one additional record. -/
theorem OutputCounted.transmit (sent : OutputCounted tx i hash sig method ptr q n s)
    (scratch : Memory) :
    ∃ z, OutputScriptUpdate tx i hash sig method ptr q n scratch s z ∧
      OutputReturned tx i hash sig method ptr q n z := by
  have space := sent.held.ctx.space
  obtain ⟨v, sentBytes⟩ := sent.state.transmit space sent.held.sourceSlice
    (by decide) sent.held.scriptRoom scratch
  have slots := sent.output.keep sentBytes.frame (by decide)
  have held := sent.held.after sentBytes.frame (by decide)
  obtain ⟨top, _, gor, seg, low, high⟩ := sentBytes.caller
  have image := SigningSerial.outputMethod sentBytes.ready.linked
  have prev := CloneOutput.prior space
  obtain ⟨before, z, path, fetch, step, pc, back, bp, thread, fs, lo, hi, mem, tag, obj⟩ :=
    wireOutputReturn (p := hashAccess space.outputs.grant) (f := v.flags) (fs := v.fsBase)
      (btcdAMD64TxEncodeBodyBase + 679) image.1
      (image.2.1.mono (fun a h => ⟨h.1, .inl (prev.1 a h.2)⟩))
      (cloneRead (p := space.outputs.grant) prev (by decide)) top slots.2.1 (by decide)
  rw [← sentBytes.pc] at path
  refine ⟨z, ⟨sent, v, sentBytes, before, z, path, fetch, step, rfl⟩, mem.symm ▸ held,
    ?_, pc, ⟨back, bp.trans slots.1, thread.trans gor, fs.trans seg, lo.trans low,
      hi.trans high⟩, tag.trans sentBytes.result.1, obj.trans sentBytes.result.2⟩
  change WireWriter z.mem (SerializerOutputs.bytes sent.held.ctx.effective (n + 1))
  rw [mem, ← sent.held.encoded]
  exact sentBytes.ready

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
