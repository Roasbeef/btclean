import BtcLean.Impl.ISA.RV64.EngineWitnessCopied

/-!
  # Reading the RV64 CHECKSIG verifier at its final location

  Checked claims:
  * The nil test agrees with both independent parse results.
  * Failure leaves the local verifier empty and preserves the parse error.
  * Success retains every live field at +432.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d : State}

/-- The successful branch supplies the signature verifier and its
embedded base record at the actual receiver address. -/
def ActiveVerifier (heap : Memory) (base : Word) (t : State) (k : UInt8) : Prop :=
  readLE heap base 1 = 1 ∧
  readLE heap (base + 8) 8 = t.regs 16 ∧
  SliceAt heap (base + 16) (t.regs 13) (t.regs 14) (t.regs 15) ∧
  SliceAt heap (base + 40) (t.regs 13) (t.regs 14 + -1) (t.regs 15) ∧
  SliceAt heap (base + 64) (t.regs 10) (t.regs 11) (t.regs 12) ∧
  SliceAt heap (base + 88) 0x9000 25 25 ∧
  (readLE heap (base + 112) 4).truncate 32 = k.toBitVec.zeroExtend 32

/-- The live interface tag is nil exactly when the two primitives
accept the public key and the signature without its hash type. -/
theorem Copied.acceptedWith {bits : Word} (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (run : ParseReturned t u w method signature key bits) :
    out.regs 13 = 0 ↔
      keyParses key.data = true ∧ signatureParses signature.data.dropLast = true := by
  rw [copy.error.1]
  exact built.acceptedWith back run

/-- A clear-flag call takes the nil branch exactly on joint success. -/
theorem Copied.accepted (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (run : ParseReturned t u w method signature key) :
    out.regs 13 = 0 ↔
      keyParses key.data = true ∧ signatureParses signature.data.dropLast = true :=
  copy.acceptedWith built back run

/-- When the interface is non-nil, the local verifier is entirely
zero, and the saved error rules out verification for every digest. -/
theorem Copied.rejectedWith {bits : Word} (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (run : ParseReturned t u w method signature key bits)
    (bad : out.regs 13 ≠ 0) :
    out.regs 13 = btcdRV64ErrorStringITabBase ∧ out.regs 14 = btcdRV64ECDSAParseErrorBase ∧
      (∀ j, j < 36 → readLE out.mem (checkSigSP + 432 + word (8 * j)) 8 = 0) ∧
      ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
        false := by
  rw [copy.error.1] at bad
  obtain ⟨tag, obj, failed⟩ := built.rejectedWith back run bad
  rw [copy.mem]
  exact ⟨copy.error.1.trans tag, copy.error.2.trans obj, fun j hj =>
    (verifierMoves_slot d.mem j hj).trans (built.empty bad j hj), failed⟩

/-- A failed clear-flag parse likewise leaves all output words empty. -/
theorem Copied.rejected (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (run : ParseReturned t u w method signature key)
    (bad : out.regs 13 ≠ 0) :
    out.regs 13 = btcdRV64ErrorStringITabBase ∧ out.regs 14 = btcdRV64ECDSAParseErrorBase ∧
      (∀ j, j < 36 → readLE out.mem (checkSigSP + 432 + word (8 * j)) 8 = 0) ∧
      ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
        false :=
  copy.rejectedWith built back run bad

/-- The successful path keeps tag one, the engine, both signatures,
the key, the 25-byte locking program and the original hash type. -/
theorem Copied.fieldsWith {bits : Word} (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (run : ParseReturned t u w method signature key bits)
    (ok : out.regs 13 = 0) :
    ActiveVerifier out.mem (checkSigSP + 432) t method := by
  rw [copy.error.1] at ok
  obtain ⟨vm, ⟨p, n, cap⟩, ⟨q, short, lim⟩, ⟨ptr, len, room⟩, ⟨script, size, space⟩, k⟩ :=
    built.fieldsWith back run ok
  obtain ⟨kind, last⟩ := verifierMoves_parts d.mem
  have slot := verifierMoves_slot d.mem
  rw [copy.mem]
  exact ⟨kind.trans (built.filled ok).1, (slot 1 (by decide)).trans vm,
    ⟨(slot 2 (by decide)).trans p, (slot 3 (by decide)).trans n, (slot 4 (by decide)).trans cap⟩,
    ⟨(slot 5 (by decide)).trans q, (slot 6 (by decide)).trans short,
      (slot 7 (by decide)).trans lim⟩,
    ⟨(slot 8 (by decide)).trans ptr, (slot 9 (by decide)).trans len,
      (slot 10 (by decide)).trans room⟩,
    ⟨(slot 11 (by decide)).trans script, (slot 12 (by decide)).trans size,
      (slot 13 (by decide)).trans space⟩, last.trans k⟩

/-- A successful clear-flag parse leaves the same measured verifier fields. -/
theorem Copied.fields (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (run : ParseReturned t u w method signature key)
    (ok : out.regs 13 = 0) :
    ActiveVerifier out.mem (checkSigSP + 432) t method :=
  copy.fieldsWith built back run ok

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
