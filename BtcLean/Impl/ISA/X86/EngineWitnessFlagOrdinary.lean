import BtcLean.Impl.ISA.X86.EngineWitnessFlagSignerDigest

/-!
  # The ordinary x86-64 signing path on the selected transaction

  The same flag word, transaction and input survive every checked
  clone, edit, serialization and digest return. The caller chooses
  the continuation at the actual verifier link.

  Checked claims:
  * Every ordinary mode returns the independent selected digest.
  * All admissible service replies preserve the constructor fields.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

private theorem returnedFields {e c : State} (result : SignerReturned u e c)
    (view : ConstructorView m u.mem flags i) : ConstructorView m c.mem flags i := by
  have upper := result.frame.upper
  refine ⟨(upper _ _ (by decide) (by decide)).trans view.argument,
    (upper _ _ (by decide) (by decide)).trans view.index, ?_,
    (upper _ _ (by decide) (by decide)).trans view.witness,
    (upper _ _ (by decide) (by decide)).trans view.taproot⟩
  intro k hk
  apply Eq.trans _ (view.header k hk)
  apply upper <;> interval_cases k <;> decide

/-- From the regular mode cut to the public verifier return, each
continuation uses the previous measured state. The next step observes
the actual flag word and transaction after the digest returns. -/
def OrdinaryThrough (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat) (hash : List UInt8)
    (signature : Token) (method : UInt8) (u : State) (next : State → Prop) : Prop :=
  ∃ v t a b, SigningCut u v 107 ∧ SigningImages v.mem ∧ ConstructorView m v.mem flags i ∧
    TxFixture.BodyAt v.mem (window 0 + 8) i tx.body ∧ Core.Heap.Preserved live old 296 m v.mem ∧
    Filtered tx i hash signature method u v t a b ∧
    ∀ first second third fourth, ∃ y z w,
      Cloned tx i hash signature method u a b y z first second third fourth ∧
      Edited tx i hash signature method u z w ∧
      WriterThrough tx i hash signature method u w fun x _ r =>
        EncoderThrough tx i hash signature method u x r fun _ _ q =>
          WireThrough tx i hash signature method (u.regs 0) q fun exit =>
            TagThrough tx i hash signature method (u.regs 0) q exit fun atSum =>
              DigestThrough tx i hash signature method u atSum fun c =>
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
    (go : ∀ {e c}, SignerReturned u e c →
      ShaReply.argument c.mem (c.regs 0) (c.regs 3) =
        (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes →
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
  obtain ⟨t, a, b, path⟩ := filtered caller site cut images size
  refine ⟨v, t, a, b, cut, images, fields, bodyAt, kept, path, ?_⟩
  intro first second third fourth
  obtain ⟨y, z, copy⟩ := path.clone caller site cut size first second third fourth
  obtain ⟨w, edited⟩ := copy.edit path size regular
  refine ⟨y, z, w, copy, edited, ?_⟩
  apply edited.body caller site cut path copy size regular
  have valid := caller.loader.valid
  have bounds := caller.loader.bounds
  intro d out x g q result allocation frame body space
  apply writeBody body space valid size regular bounds
  intro exit done
  apply writeTag done body.code frame valid regular
  intro atSum ready current
  apply readDigest ready site current allocation space valid regular
  intro e c ret digest
  have seen := returnedFields ret view
  have retained := site.kept.trans ret.frame.kept
  exact ⟨seen, caller.embedded seen (transactionKept retained), retained, go ret digest seen⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
