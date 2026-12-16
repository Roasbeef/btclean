import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagExit

/-!
  # The x86-64 double-hash driver resumes with the whole legacy preimage

  Checked claims:
  * The checked writer and callback return with the independent preimage in the receiver.
  * Mathematically finishing that state and hashing its bytes once more gives the legacy digest.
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

variable {sp : Word} {origin : Memory}

open BtcLean.Script.Sighash

/-- Both actual returns restore the driver with the serialized transaction
and original method. These bytes are the independent signing preimage. -/
theorem TagWriter.message (done : BodyReturned tx i hash sig method ptr q z)
    (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (call : TagWriter origin (hashAccess done.ctx.space.outputs.grant) method
      (Codec.encode done.ctx.effective) t)
    (reply : ShaWriteGrant scratch (btcdAMD64BinaryWriteBase + 215)
      (Codec.encode done.ctx.effective) (Codec.encode method.toUInt32) t u) :
    let access := hashAccess done.ctx.space.outputs.grant
    ∃ s v, Returns access u (· = s) ∧ Returns access s (· = v) ∧
      MessageReady origin (legacyPreimage (keyHashCode hash sig) tx.body i method.toUInt32) v ∧
      v.fsBase = t.fsBase := by
  obtain ⟨sent, fs⟩ := call.transmit reply
  obtain ⟨s, v, back, ret, state, seg⟩ := sent.exit done.ctx.space
  have eq := LegacySigning.preimage (code := LegacyInputs.keyHashScript hash sig done.ctx.size)
    (hashType := method.toUInt32) valid regular
    (LegacyInputs.keyHash_encoded (sig := sig) done.ctx.size)
  exact ⟨s, v, back, ret, (congrArg (MessageReady origin · v) eq).mp state, seg.trans fs⟩

/-- The receiver at the actual driver slot holds the entire preimage.
Finishing the state and applying SHA-256 again gives the selected legacy
digest. This equality is independent of the subsequent hash calls. -/
theorem MessageReady.digest {tag : UInt32} (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle tag ∧ tx.body.outputs.val.length ≤ i))
    (state : MessageReady origin (legacyPreimage code tx.body i tag) v) :
    let ptr := readLE v.mem (v.regs 4 + 88) 8
    ShaStream.At v.mem ptr (legacyPreimage code tx.body i tag) ∧
      Sha256.sha256 (ShaStream.finish v.mem ptr) = (legacy code tx i tag).val := by
  dsimp only
  have saved : readLE v.mem (v.regs 4 + 88) 8 = hashPtr := by
    rw [state.caller.1]
    exact state.upper.2.2.2.2.1
  rw [saved, state.data.ready.stream.finish,
    legacy_eq_digest _ _ valid (fun single => Nat.lt_of_not_ge fun h => regular ⟨single, h⟩)]
  exact ⟨state.data.ready.stream, rfl⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
