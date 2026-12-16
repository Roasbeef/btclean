import BtcLean.Impl.ISA.X86.EvalCompactCalls
import BtcLean.Impl.ISA.X86.EvalCompactLeave
import BtcLean.Impl.ISA.X86.VerifyUnlockWriterFrame

/-!
  # Memory preserved across x86-64 CompactSize calls

  Each nested write may use all four KiB below its own return
  address. Only the SHA receiver and the helper's local stack can
  change. The caller's link is above both saved registers.

  Checked claims:
  * The helper frame preserves the complete code of both writer calls.
  * The loaded transaction checker supplies both executable images.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

/-- The output writer's two pushes, local area and link place its nested
CompactSize call 48 bytes below the direct caller. -/
def countBase (nested : Bool) : Word :=
  if nested then compactBase - 48 else compactBase

/-- The SHA call pushes a link eight bytes below the helper's locals. -/
def countLink (nested : Bool) : Word := countBase nested - 8

/-- The interval from the bottom of the full SHA scratch space to
the end of the receiver accounts for the optional output frame. -/
def countSpan (nested : Bool) : Nat := if nested then 4944 else 4896

/-- The full nested frame through the end of the receiver is writable. -/
theorem countWritable (nested : Bool) :
    UserSpan permissions.writable (scratchAt (countLink nested)) (countSpan nested) := by
  cases nested <;> exact writable (by decide) (by decide)

variable {nested : Bool}

/-- Only the receiver, the helper's 56-byte frame, the nested link
and the full nested scratch range can change inside CompactSize. -/
def CompactFrame (m heap : Memory) (nested : Bool := false) : Prop :=
  ∀ a k, DisjointRead (scratchAt (countLink nested)) 4160 a k →
    DisjointRead writerContext 104 a k → readLE heap a k = readLE m a k

/-- The two writer ranges are inside the caller's reserved frame. -/
theorem CompactFrame.span (h : CompactFrame m heap nested) :
    Scan.Framed m heap (scratchAt (countLink nested)) (countSpan nested) := by
  intro a k gap
  refine h _ _ ?_ ?_
  · simpa using gap.storeField 0 4160 (by cases nested <;> decide)
  cases nested
  · exact gap.storeField 4792 104 (by decide)
  exact gap.storeField 4840 104 (by decide)

/-- Both the CompactSize helper and its SHA writer have mapped and
executable bodies in the same memory. -/
def CompactImages (m : Memory) : Prop :=
  (Mapped coreAMD64WriteCompactSizeBase coreAMD64WriteCompactSize m ∧
    UserSpan permissions.executable coreAMD64WriteCompactSizeBase coreAMD64WriteCompactSize.size) ∧
  (Mapped coreAMD64Sha256WriteBase coreAMD64Sha256Write m ∧
    UserSpan permissions.executable coreAMD64Sha256WriteBase coreAMD64Sha256Write.size)

/-- A change inside the extended local frame preserves both linked bodies. -/
theorem CompactImages.after {lo : Word} {len : Nat} (h : CompactImages m)
    (frame : Scan.Framed m heap lo len)
    (wr : UserSpan permissions.writable lo len := by exact writable (by decide) (by decide)) :
    CompactImages heap := by
  exact ⟨⟨frame.mapped (Eval.Payload.textAway wr h.1.2) h.1.1, h.1.2⟩,
    frame.mapped (Eval.Payload.textAway wr h.2.2) h.2.1, h.2.2⟩

/-- The loaded legacy caller supplies the pinned CompactSize and SHA code. -/
theorem Source.compactImages [supplied : Core.CallerMemory (BitVec 64)]
    (h : Source hash m) (size : hash.length = 20) : CompactImages m := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  have ex : UserSpan permissions.executable coreAMD64WriteCompactSizeBase
      coreAMD64WriteCompactSize.size := executable (by decide) (by decide +kernel)
  exact ⟨⟨h.loaded (Segment.mappedWith (i := imageIndex coreAMD64WriteCompactSizeBase) ok rfl)
    ex (held (by decide +kernel)) (by decide), ex⟩, (h.writerCode size).2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
