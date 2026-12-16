import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagExit

/-!
  # The RV64 signing message at the original driver

  Checked claims:
  * The measured stream represents the independent legacy preimage at the selected input.
  * Mathematical finalization and a second hash of that state give its legacy digest.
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

/-- Each allowed update and the two checked returns produce a state
for the original transaction's preimage, including both deletion cases. -/
theorem TagWriter.message (size : h.length = 20) (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (writer : TagWriter baseMem method (Codec.encode (LegacySigning.modified tx.body i
      (LegacyInputs.keyHashScript h sig size) method.toUInt32)) t)
    (reply : ShaWriteGrant scratch (btcdRV64BinaryWriteBase + 134)
      (Codec.encode (LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript h sig size) method.toUInt32))
      (Codec.encode method.toUInt32) t u) :
    ∃ v, CheckedTrace permissions u v ∧
      MessageReady baseMem (legacyPreimage (keyHashCode h sig) tx.body i method.toUInt32) v := by
  obtain ⟨v, path, state⟩ := TagWriter.finish writer reply
  have eq := LegacySigning.preimage (code := LegacyInputs.keyHashScript h sig size)
    (hashType := method.toUInt32) valid regular (LegacyInputs.keyHash_encoded (sig := sig) size)
  rw [eq] at state
  exact ⟨v, path, state⟩

/-- The receiver is read through the saved driver pointer. Finalizing
its recorded words and hashing that result mathematically gives the
legacy digest. This statement does not execute either hash call. -/
theorem MessageReady.digest {tag : UInt32} (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle tag ∧ tx.body.outputs.val.length ≤ i))
    (state : MessageReady baseMem (legacyPreimage code tx.body i tag) v) :
    let ptr := readLE v.mem (driverSP + 96) 8
    ShaStream.At v.mem ptr (legacyPreimage code tx.body i tag) ∧
      Sha256.sha256 (ShaStream.finish v.mem ptr) = (legacy code tx i tag).val := by
  dsimp only
  rw [state.support.digest, state.ready.stream.finish,
    legacy_eq_digest _ _ valid (fun single => Nat.lt_of_not_ge fun h => regular ⟨single, h⟩)]
  exact ⟨state.ready.stream, rfl⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
