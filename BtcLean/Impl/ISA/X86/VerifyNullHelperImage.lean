import BtcLean.Impl.ISA.X86.VerifyNullPushLength
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerImage
import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingInputs

/-!
  # The loaded x86-64 helper images after OP_0

  The external reads at the null-signature helper still come from
  the original loader. They supply both encoding checks, the checker
  object, its relocated method slots and the selected method text.

  Checked claims:
  * Both encoding helpers remain mapped at their linked addresses.
  * The real table selects the mapped CHECKSIG method.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- Both checked helper images remain loaded at the original linked addresses. -/
theorem NullSource.encoding (src : NullSource hash m) (size : hash.length = 20) :
    Mapped coreAMD64CheckSignatureEncodingBase coreAMD64CheckSignatureEncoding m ∧
    Mapped coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := ordered small
  exact ⟨src.loaded (RV64.EngineWitness.Segment.mappedWith
      (i := imageIndex coreAMD64CheckSignatureEncodingBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide),
    src.loaded (RV64.EngineWitness.Segment.mappedWith
      (i := imageIndex coreAMD64CheckPubKeyEncodingBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)⟩

/-- The checked caller retains the original word at a protected
field of the loader at or above the locking-script object. -/
private theorem nullCheckerField {deep : Bool} {a value : Word} (source : NullSource hash m deep)
    (size : hash.length = 20) (range : a.toNat + 8 ≤ 2 ^ 64 ∧ 0x3000 ≤ a.toNat)
    (safe : ExternalAt deep a 8)
    (field : (parts (Script.payToPubKeyHashScript hash))[imageIndex a]? =
      some (.field a value)) : readLE m a 8 = value := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have original := Segment.readFieldWith (fallback := supplied.bytes)
    (ordered small) field
  obtain ⟨sig, _, _, _, lock, keep⟩ := source
  have init := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  exact (keep _ _ safe).trans ((lock.frame.1 _ _ safe.1).trans
    ((init _ _ (Core.SplitScript.apart ⟨range.1, Or.inr range.2⟩)).trans original))

/-- The checker and method image survive the actual input scripts
and all prior effects, including the earlier temporary releases. -/
theorem NullSource.checker {deep : Bool} (source : NullSource hash m deep)
    (size : hash.length = 20) :
    CheckerImage m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have image : Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature m :=
    source.loaded (Segment.mappedWith (i := imageIndex coreAMD64CheckECDSASignatureBase)
      (ordered small) rfl) (executable (by decide) (by decide +kernel))
      (held (by decide +kernel)) (by decide)
  refine ⟨nullCheckerField source size (by decide) ?_ rfl,
    Eq.trans (nullCheckerField source size (by decide) ?_ rfl) checkerTargets.2.1,
    Eq.trans (nullCheckerField source size (by decide) ?_ rfl) checkerTargets.2.2.1, image⟩
  all_goals
    exact ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      by cases deep <;> exact separate (by decide) (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
