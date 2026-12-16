import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyDecisionReach

/-!
  # The x86-64 SHA-256 writer inside SignatureHash

  The same loaded constants initialize the locking script's HASH160
  computation and the ordinary legacy preimage digest. The writer
  calls use distinct text segments from the original loader.

  Checked claims:
  * The eight original chaining words survive up to the writer call.
  * The SHA constructor and Write entry remain mapped and executable.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The ordinary caller retains the original SHA-256 initial words. -/
theorem Source.writerIV (h : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV m := by
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := h
  have init : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV
      (memory (Script.payToPubKeyHashScript hash)) :=
    Segment.mappedWith (i := imageIndex coreAMD64Sha256IVBase)
      (ordered ((Spend.keyHashLength size).le.trans (by decide))) rfl
  have original := (Core.SplitScript.frame
    (memory (Script.payToPubKeyHashScript hash)) sig).mapped
    (Core.SplitScript.apart (by decide)) init
  have safe : External coreAMD64Sha256IVBase coreAMD64Sha256IV.size := by
    refine ⟨⟨held (by decide), ?_, ?_, fun _ => ?_⟩, ?_⟩
    all_goals exact separate (by decide) (by decide) (by decide)
  intro j hj
  have access : External (coreAMD64Sha256IVBase + BitVec.ofNat 64 j) 1 :=
    ⟨safe.1.field j 1 hj, safe.2.field j 1 hj⟩
  have eq := (keep _ _ access).trans (lock.frame.1 _ _ access.1)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  refine Eq.trans ?_ (original j hj)
  simpa [Split.memory, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- Both SHA-256 calls have mapped executable code in the
current memory of the transaction signature checker. -/
theorem Source.writerCode (h : Source hash m) (size : hash.length = 20) :
    (Mapped coreAMD64Sha256CtorBase coreAMD64Sha256Ctor m ∧
      UserSpan permissions.executable coreAMD64Sha256CtorBase coreAMD64Sha256Ctor.size) ∧
    (Mapped coreAMD64Sha256WriteBase coreAMD64Sha256Write m ∧
      UserSpan permissions.executable coreAMD64Sha256WriteBase coreAMD64Sha256Write.size) := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  have ctorEx : UserSpan permissions.executable coreAMD64Sha256CtorBase
      coreAMD64Sha256Ctor.size := executable (by decide) (by decide +kernel)
  have writeEx : UserSpan permissions.executable coreAMD64Sha256WriteBase
      coreAMD64Sha256Write.size := executable (by decide) (by decide +kernel)
  exact ⟨⟨h.loaded (Segment.mappedWith (i := imageIndex coreAMD64Sha256CtorBase) ok rfl)
    ctorEx (held (by decide +kernel)) (by decide), ctorEx⟩,
    h.loaded (Segment.mappedWith (i := imageIndex coreAMD64Sha256WriteBase) ok rfl)
      writeEx (held (by decide +kernel)) (by decide), writeEx⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
