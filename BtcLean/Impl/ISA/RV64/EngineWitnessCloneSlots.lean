import BtcLean.Impl.ISA.RV64.EngineWitnessCloneCall
import BtcLean.Impl.ISA.Spend.TxCopyHeader

/-!
  # The original message and script at the transaction copy

  Checked claims:
  * The original source header and every pointed-to record are intact.
  * The saved script, method, selected index and return address still
    occupy the signing caller's frame.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

/-- The words the signing caller needs after the transaction copy. -/
def CloneSlots (ptr : Word) (n i : Nat) (method : UInt8) (m : Memory) : Prop :=
  readLE m signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76 ∧
  (readLE m (signingSP + 52) 4).truncate 32 =
    (method.toBitVec.zeroExtend 64 &&& 31).truncate 32 ∧
  readLE m (signingSP + 56) 8 = 25 ∧ readLE m (signingSP + 64) 8 = word n ∧
  readLE m (signingSP + 136) 8 = ptr ∧
  (readLE m (signingSP + 272) 4).truncate 32 = method.toBitVec.zeroExtend 32 ∧
  readLE m (signingSP + 280) 8 = window 0 + 8 ∧
  readLE m (signingSP + 288) 8 = word i

/-- Three script spills and all earlier signing arguments survive the call. -/
theorem CloneCall.slots (call : CloneCall t c) (exit : StripReturned ptr code v t)
    (cut : SigningCut u v 116) (entry : LegacyHashAt m body i h bytes method j s u) :
    CloneSlots ptr code.length i method c.mem := by
  have high (off : Word) (w : Nat) (lo : 144 ≤ off.toNat) (hi : off.toNat + w ≤ 296) :
      readLE c.mem (signingSP + off) w = readLE v.mem (signingSP + off) w := by
    have gap : (signingSP + off).toNat = signingSP.toNat + off.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt (Nat.add_le_add_left (show off.toNat ≤ 296 by omega) _) (by decide)
    rw [call.frame, exit.frame.1]
    all_goals
      apply separate (by decide) (by rw [gap, Nat.add_assoc]
                                     exact (Nat.add_le_add_left hi _).trans (by decide))
      left
      rw [gap]
      exact le_trans (by decide) (Nat.add_le_add_left lo signingSP.toNat)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [call.mem, signingScript]
    iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact exit.saved cut entry
  · rw [call.mem, signingScript]
    simp (disch := decide) only [DisjointRead.read_field]
    rw [exit.frame.1 _ _ (separate (by decide) (by decide) (by decide)), cut.mem,
      signingSaved, readLE_store32, entry.args.1]
  · rw [call.mem, signingScript, Scan.read_eight, exit.args.2.2]
  · simp (disch := decide) only [call.mem, signingScript, DisjointRead.read_field,
      Scan.read_eight, exit.args.2.1]
  · simp (disch := decide) only [call.mem, signingScript, DisjointRead.read_field,
      Scan.read_eight, exit.args.1]
  · rw [high _ _ (by decide) (by decide), cut.mem, signingSaved]
    simp (disch := decide) only [DisjointRead.read_field, readLE_store32, entry.args.1]
    simp
  · rw [high _ _ (by decide) (by decide), cut.mem, signingSaved]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, entry.args.2.1]
  rw [high _ _ (by decide) (by decide), cut.mem, signingSaved]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, entry.args.2.2]

/-- The signing layout recovers the selected body after the preserved transaction reads. -/
theorem CloneCall.bodyAtOfLayout {source : Memory}
    (call : CloneCall t c) (exit : StripReturned ptr code v t)
    (cut : SigningCut u v 116)
    (entry : LegacyHashAt source body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source body i input sig h) :
    TxFixture.BodyAt c.mem (c.regs 10) i body := by
  have hold := transactionKept (entry.kept.trans (call.kept exit cut))
  have tx := layout.bodyAt selected script hold
  rw [call.arg]
  apply tx.moved
  intro k hk
  refine Eq.trans ?_ (entry.tx.sameHeader tx k hk)
  rw [entry.args.2.1, call.frame, exit.frame.1, cut.mem, signingSaved_frame]
  all_goals interval_cases k <;> exact separate (by decide) (by decide) (by decide)

/-- The source register addresses all eight original header words and
every transaction record, including the separately installed selected input. -/
theorem CloneCall.bodyAt (call : CloneCall t c) (exit : StripReturned ptr code v t)
    (cut : SigningCut u v 116)
    (entry : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    TxFixture.BodyAt c.mem (c.regs 10) i body := by
  exact CloneCall.bodyAtOfLayout call exit cut entry selected script
    (.fixture entry.tx unlock size input)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
