import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyPreserved
import BtcLean.Impl.ISA.X86.MovdquRip

/-!
  # The x86-64 integer-one constant at the legacy hash branch

  The constant is data outside the executable interval. It is
  installed by its own ordered segment, above the changing stack
  and below the allocator. The checker preserves it as an external
  read through both script runs and the hash call.

  Checked claims:
  * The saved source still contains every byte of the linked object.
  * The two sixteen-byte vector reads have permission in the reached memory.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

/-- The read-only data segment for uint256::ONE has the pinned bytes
at the linked address throughout the preserved caller. -/
theorem Source.legacyOne [supplied : Core.CallerMemory (BitVec 64)]
    (h : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64LegacyOneBase coreAMD64LegacyOne m ∧
    UserSpan permissions.readable coreAMD64LegacyOneBase 32 := by
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := h
  have init : Mapped coreAMD64LegacyOneBase coreAMD64LegacyOne
      (memory (Script.payToPubKeyHashScript hash)) :=
    Segment.mappedWith (i := imageIndex coreAMD64LegacyOneBase)
      (ordered ((Spend.keyHashLength size).le.trans (by decide))) rfl
  have original := (Core.SplitScript.frame
    (memory (Script.payToPubKeyHashScript hash)) sig).mapped
    (Core.SplitScript.apart (by decide)) init
  have safe : External coreAMD64LegacyOneBase coreAMD64LegacyOne.size := by
    refine ⟨⟨held (by decide), ?_, ?_, fun _ => ?_⟩, ?_⟩
    all_goals exact separate (by decide) (by decide) (by decide)
  refine ⟨?_, readable (by decide)⟩
  intro j hj
  have access : External (coreAMD64LegacyOneBase + BitVec.ofNat 64 j) 1 :=
    ⟨safe.1.field j 1 hj, safe.2.field j 1 hj⟩
  have eq := (keep _ _ access).trans (lock.frame.1 _ _ access.1)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  refine Eq.trans ?_ (original j hj)
  simpa [Split.memory, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
