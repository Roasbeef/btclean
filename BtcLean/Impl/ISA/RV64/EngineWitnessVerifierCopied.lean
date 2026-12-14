import BtcLean.Impl.ISA.RV64.EngineWitnessCopiedInputs

/-!
  # The RV64 CHECKSIG branch after both verifier copies

  Checked claims:
  * The selected input reaches the nil test with the active receiver or parse error.
  * Each primitive scratch choice is independent of the branch taken.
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

/-- On success the final receiver's program pointer still addresses
the original 25-byte locking script. -/
theorem Copied.program (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) (size : h.length = 20)
    (ok : out.regs 13 = 0) :
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      out.mem (readLE out.mem (checkSigSP + 520) 8 + word j) =
        (Script.payToPubKeyHashScript h)[j].toBitVec := by
  have nil := copy.error.1.symm.trans ok
  have fromPtr := (built.fields back run nil).2.2.2.2.1.1
  have toPtr := (copy.fields built back run ok).2.2.2.2.2.1.1
  change readLE out.mem (checkSigSP + 520) 8 = 0x9000 at toPtr
  change readLE d.mem (checkSigSP + 96) 8 = 0x9000 at fromPtr
  have bytes := built.program back choice run entry size nil
  rw [fromPtr] at bytes
  intro j hj
  rw [toPtr]
  exact (copy.kept.byte (high (by decide) (by decide : (0x9000 : Word).toNat + 25 ≤ 0x4000000))
    (separate (by decide) (by decide) (by decide))
    (show j < 25 by rwa [← keyHashLength size])).trans (bytes j hj)

/-- The linked error interface and its 44-byte message remain
accessible after the two CHECKSIG copies. -/
theorem Copied.issue (copy : Copied signature d out) (built : Constructed b d)
    (back : VerifierRecord t w y b) (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (data : Segment.Installed m verifierData) : ParseIssue out.mem :=
  parseIssue data (entry.kept.trans ((built.kept back choice run).trans copy.kept))

/-- Both outcomes reach the interface branch after the second copy.
The saved signature length and the verifier belong to the selected input. -/
theorem verifierCopied (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m body i sig h signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, Constructed b d ∧ ∃ z, Copied signature d z) := by
  apply CheckSigThroughIn.continueWith (verifierConstructed bounds selected script unlock size same)
  rintro _ a _ code ⟨s, t, u, out, method, entry, run⟩
  exact ⟨s, t, u, out, method, entry,
    run.continueWith (fun _ ⟨w, done, y, choice, b, back, d, built⟩ =>
      ⟨w, done, y, choice, b, back, d, built,
        built.resume back choice done entry.encoding.parser code⟩)⟩

/-- A selected input in a block within the weight bound reaches the
same checked branch for every primitive scratch choice. -/
theorem verifierCopied_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, Constructed b d ∧ ∃ z, Copied signature d z) :=
  verifierCopied (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
