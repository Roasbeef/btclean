import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCallbackBody

/-!
  # The message at the original callback closure

  Checked claims:
  * The actual transaction and method words are read via the closure register.
  * Their independent encoding and digest equal the legacy specification.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The captured body pointer, low method word and result pointer
remain readable at the checked indirect call. -/
theorem CallbackCall.capture (call : CallbackCall e f) (state : TableState x e)
    (writer : SigningWriter tx i h sig method a b x) :
    readLE f.mem (f.regs 26 + 8) 8 = signingSP + 72 ∧
    (readLE f.mem (f.regs 26 + 16) 4).truncate 32 = method.toUInt32.toBitVec ∧
    readLE f.mem (signingSP + 232) 8 = singlePtr := by
  rw [call.mem, call.closure]
  have prior := writer.capture
  unfold SigningCapture at prior
  rw [writer.call.arg, writer.call.caller.1] at prior
  simp (disch := decide) only [state.frame.read]
  exact ⟨prior.2.1, prior.2.2.1, prior.2.2.2.2⟩

/-- The actual closure arguments recover exactly the legacy preimage
and digest under the independent codec. The encoder has yet to run. -/
theorem SerializerData.message {size : h.length = 20} {closure : Word}
    (data : SerializerData tx.body i method ptr (LegacyInputs.keyHashScript h sig size) m)
    (bodyAddr : readLE m (closure + 8) 8 = signingSP + 72)
    (tag : (readLE m (closure + 16) 4).truncate 32 = method.toUInt32.toBitVec) :
    SigningMessage tx i h sig method m closure := by
  unfold SigningMessage
  dsimp only
  rw [bodyAddr]
  exact ⟨congrArg UInt32.ofBitVec tag,
    TxCopy.body_preimage size data.valid data.regular tag data.readBody,
    TxCopy.body_digest (tx := tx) size data.valid data.regular tag data.readBody⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
