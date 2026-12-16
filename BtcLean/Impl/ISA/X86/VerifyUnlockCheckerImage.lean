import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingPath

/-!
  # The transaction checker's two relocated method slots

  The zero-bias fixture projects the checker onto its virtual
  table address point. The first slot names the linked ECDSA
  method. The later verification slot lies six pointers above
  it. The loader binds both words to the pinned relative addends.
  It does not supply a transaction or a verification result.

  Checked claims:
  * Both relocated slots name their expected targets.
  * The actual preceding calls preserve the pointer and method words.
  * The original ECDSA image remains available at the helper address.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- The address point skips two words. Its first slot and its
offset-48 slot name the transaction checker's linked methods. -/
theorem checkerTargets :
    coreAMD64TransactionCheckerSlot = coreAMD64TransactionCheckerVTableBase + 16 ∧
    coreAMD64TransactionCheckerRelocations[1] = coreAMD64CheckECDSASignatureBase ∧
    coreAMD64TransactionCheckerRelocations[7] = 0x831710 ∧
    coreAMD64TransactionCheckerTarget = coreAMD64CheckECDSASignatureBase := by decide +kernel

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked caller retains the original word at a protected
field of the loader at or above the locking-script object. -/
theorem Source.checkerField {deep : Bool} {a value : Word} (source : Source hash m deep)
    (size : hash.length = 20) (range : a.toNat + 8 ≤ 2 ^ 64 ∧ 0x3000 ≤ a.toNat)
    (safe : ExternalAt deep a 8)
    (field : (parts (Script.payToPubKeyHashScript hash))[imageIndex a]? =
      some (.field a value)) : readLE m a 8 = value := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have original := Segment.readFieldWith (fallback := supplied.bytes)
    (ordered small) field
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := source
  have init := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  exact (keep _ _ safe).trans ((lock.frame.1 _ _ safe.1).trans
    ((init _ _ (Core.SplitScript.apart ⟨range.1, Or.inr range.2⟩)).trans original))

/-- The checker pointer is installed in the caller object, the two
method slots have the pinned values and the first method is mapped. -/
def CheckerImage (m : Memory) : Prop :=
  readLE m 0x4800 8 = coreAMD64TransactionCheckerSlot ∧
  readLE m coreAMD64TransactionCheckerSlot 8 = coreAMD64CheckECDSASignatureBase ∧
  readLE m (coreAMD64TransactionCheckerSlot + 48) 8 = 0x831710 ∧
  Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature m

/-- The checker and method image survive the actual input scripts
and all prior effects, including the earlier temporary releases. -/
theorem Source.checker {deep : Bool} (source : Source hash m deep) (size : hash.length = 20) :
    CheckerImage m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have image : Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature m :=
    source.loaded (Segment.mappedWith (i := imageIndex coreAMD64CheckECDSASignatureBase)
      (ordered small) rfl) (executable (by decide) (by decide +kernel))
      (held (by decide +kernel)) (by decide)
  refine ⟨source.checkerField size (by decide) ?_ rfl,
    Eq.trans (source.checkerField size (by decide) ?_ rfl) checkerTargets.2.1,
    Eq.trans (source.checkerField size (by decide) ?_ rfl) checkerTargets.2.2.1, image⟩
  all_goals
    exact ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      by cases deep <;> exact separate (by decide) (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
