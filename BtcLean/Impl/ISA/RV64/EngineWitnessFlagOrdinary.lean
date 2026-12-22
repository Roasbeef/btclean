import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSignerDigest

/-!
  # The ordinary RV64 signing path on the selected transaction

  The same flag word, transaction and input survive every checked
  clone, edit, serialization and digest return. The caller chooses
  the continuation at the actual verifier link.

  Checked claims:
  * Every ordinary mode returns the independent selected digest.
  * All admissible service replies preserve the constructor fields.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

private theorem returnedFields {c : State} {bytes : List UInt8}
    (result : VerifierDigest u c bytes) (view : ConstructorView m u.mem flags i) :
    ConstructorView m c.mem flags i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans view.argument
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans view.index
  · intro k hk
    apply Eq.trans _ (view.header k hk)
    apply result.upper
    · interval_cases k <;> decide
    · interval_cases k <;> decide
    interval_cases k <;> exact separate (by decide) (by decide) (by decide)
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans view.witness
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans view.taproot

/-- From the regular mode cut to the public verifier return, each
continuation uses the previous measured state. The next step observes
the actual flag word and transaction after the digest returns. -/
def OrdinaryThrough (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat) (hash : List UInt8)
    (signature : Token) (method : UInt8) (u : State) (next : State → Prop) : Prop :=
  ∃ v t a b, SigningCut u v 116 ∧ SigningImages v.mem ∧ ConstructorView m v.mem flags i ∧
    TxFixture.BodyAt v.mem (window 0 + 8) i tx.body ∧ Core.Heap.Preserved live old 296 m v.mem ∧
    Filtered tx i hash signature method u v t a b ∧
    ∀ first second third fourth, ∃ y z w,
      Cloned tx i hash signature method u a b y z first second third fourth ∧
      Edited tx i hash signature method u z w ∧
      WriterThrough tx i hash signature method u w fun x _ r =>
        EncoderThrough tx i hash signature method u x r fun base _ q =>
          WireThrough tx i hash signature method (u.regs 10) base q fun exit =>
            TagThrough tx i hash signature method base exit fun atSum =>
              DigestThrough tx i hash signature method u base atSum fun c =>
                ConstructorView m c.mem flags i ∧
                TxFixture.BodyAt c.mem (window 0 + 8) i tx.body ∧
                Core.Heap.Preserved live old 296 m c.mem ∧ next c

/-- For any method other than missing-output SINGLE, every service
reply returns the specified digest and retains the original caller. -/
theorem ordinary (caller : ConstructorCaller m tx.body i input sig
    (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (mode : SigningBranch m flags tx i hash signature method u) (size : hash.length = 20)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → Prop}
    (go : ∀ {c}, VerifierDigest u c (Sighash.legacy (keyHashCode hash signature.data)
      tx i method.toUInt32).bytes →
      ConstructorView m c.mem flags i → next c) :
    OrdinaryThrough m flags tx i hash signature method u next := by
  rw [SigningBranch, ite_eq_right regular] at mode
  obtain ⟨v, cut, images, fields, bodyAt, kept⟩ := mode
  have view : ConstructorView m u.mem flags i := by
    apply fields.after
    intro addr n read
    rw [cut.mem]
    exact (signingSaved_frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)))).symm
  obtain ⟨t, a, b, path⟩ := filtered caller site cut size
  refine ⟨v, t, a, b, cut, images, fields, bodyAt, kept, path, ?_⟩
  intro first second third fourth
  obtain ⟨y, z, copy⟩ := path.clone caller site cut first second third fourth
  obtain ⟨w, edited⟩ := copy.edit path caller site cut size regular
  refine ⟨y, z, w, copy, edited, ?_⟩
  apply edited.body caller site cut path copy size regular
  have valid := caller.loader.valid
  have bounds := caller.loader.bounds
  intro x g q p stack upper prior grant body
  apply writeBody body grant bounds
  intro exit done
  apply writeTag done bounds valid size regular
  intro atSum ready
  apply readDigest ready upper prior valid regular
  intro c digest
  have seen := returnedFields digest view
  have retained := site.kept.trans digest.kept
  exact ⟨seen, caller.embedded seen (transactionKept retained), retained, go digest seen⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
