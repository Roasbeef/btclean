import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireLockFrame

/-!
  # The final RV64 base transaction word

  Checked claims:
  * The saved flag selects the lock time from the same working header.
  * The live SHA receiver sees the four little-endian bytes.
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

/-- At the last call from the body writer all preceding fields are
already present, and the argument encodes the actual lock time. -/
structure LockCall (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (u : State) : Prop where
  /-- The measured working header and both counted arrays remain live. -/
  ctx : WireBody baseMem tx i h sig method ptr u.mem
  /-- The accumulated stream holds all fields through the final output. -/
  ready : WireWriter u.mem
    (SerializerOutputs.bytes ctx.effective ctx.effective.outputs.val.length)
  /-- The live writer receives the lock time with return link +548. -/
  call : WireWordCall bodySP (btcdRV64TxEncodeBodyBase + 548) tx.body.lockTime u

/-- The retained zero marker skips witness serialization. The actual
four stores and original method slot reach the SHA method. -/
theorem OutputsComplete.lockCall (done : OutputsComplete baseMem tx i h sig method ptr t) :
    ∃ u, CheckedTrace permissions t u ∧ LockCall baseMem tx i h sig method ptr u := by
  have img := SigningSerial.bodyMethod done.ready.linked
  obtain ⟨_, _, _, _, _, _, buf, _, _⟩ := done.ctx.saved
  obtain ⟨s, trace, pc, top, gor, adr, mem⟩ :=
    wireLockBytes (v := tx.body.lockTime.toBitVec) img.1 img.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (by simpa using done.ready.fresh.2.1.field 0 4 (by decide))
      (by decide) (readable (by decide)) (by decide)
      (by rw [done.source]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [done.source]; exact done.ctx.data.fields.lock)
      done.caller.1 done.ctx.flag buf
  rw [← done.pc] at trace
  have frame : Framed t.mem s.mem buffer 8 := mem.symm ▸ wireWord_frame _ tx.body.lockTime
  have ready := done.ready.buffered frame
  have held := done.ctx.buffered frame
  have code := SigningSerial.bodyMethod ready.linked
  obtain ⟨_, _, tab, obj, _, _, _, _, cap⟩ := held.saved
  obtain ⟨u, jump, loc, ret, stack, g, _, rcvr, src, width, capacity, same⟩ :=
    wireLockCall code.1 code.2.1 (readable (by decide)) (by decide)
      ⟨by decide, readable (by decide)⟩ top tab ready.table
  rw [← pc] at jump
  refine ⟨u, trace.trans jump, same.symm ▸ held, ?_, loc, ret,
    ⟨stack, g.trans (gor.trans done.caller.2)⟩, ⟨rcvr.trans obj, src.trans adr, width,
      capacity.trans cap⟩, ?_⟩
  · change WireWriter u.mem
      (SerializerOutputs.bytes done.ctx.effective done.ctx.effective.outputs.val.length)
    rw [same]; exact ready
  rw [src, adr, width, same, mem]
  exact SerializerWord.read32 (versionBytes_read _ _ _)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
