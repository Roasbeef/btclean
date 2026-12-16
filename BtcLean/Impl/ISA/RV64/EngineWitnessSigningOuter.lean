import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBodyWriter

/-!
  # The RV64 outer verifier during serialization

  Checked claims:
  * Every protected read and verifier word survives successive changes below the driver.
  * The caller loads its signing function from the original installed image.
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


/-- The original signing text, loaded memory and verifier caller remain
available at the end of each part of the serializer. -/
structure SignerSaved (baseMem m : Memory) : Prop where
  /-- The actual original signing code remains installed. -/
  code : Loaded live old m btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash
    (TextAccess permissions btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
  /-- Protected reads agree with the hash driver's entry memory. -/
  kept : Core.Heap.Preserved live old 296 baseMem m
  /-- The verifier caller and its earlier data remain unchanged. -/
  upper : ∀ (a : Word) (n : Nat), removalSP.toNat ≤ a.toNat →
    a.toNat + n ≤ singlePtr.toNat → readLE m a n = readLE baseMem a n

/-- Preserving the protected regions and verifier words preserves
the original caller witness across a further transition. -/
theorem SignerSaved.after (saved : SignerSaved baseMem m)
    (keep : Core.Heap.Preserved live old 296 m heap)
    (above : ∀ (a : Word) (n : Nat), removalSP.toNat ≤ a.toNat →
      a.toNat + n ≤ singlePtr.toNat → readLE heap a n = readLE m a n) :
    SignerSaved baseMem heap :=
  ⟨saved.code.after keep, saved.kept.trans keep,
    fun a n lo hi => (above a n lo hi).trans (saved.upper a n lo hi)⟩

/-- The encoder invocation, receive and allocation leave the original
outer memory live when the actual body function begins. -/
theorem BodyCall.outer (call : BodyCall b d)
    (enc : EncoderAt tx i h sig method ptr x f g) (ask : ReceiveAt method g k)
    (state : ScratchAt method k b) : SignerSaved x.mem d.mem := by
  have keep := ask.call.kept.trans (state.frame.kept.trans call.kept)
  refine ⟨enc.signer.after keep, enc.state.frame.kept.trans keep, ?_⟩
  intro a n lo hi
  exact ((call.fromEncoder ask.call state).read (le_trans (by decide) lo)
    (hi.trans (by decide))).trans (enc.state.frame.read (le_trans (by decide) lo) hi)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
