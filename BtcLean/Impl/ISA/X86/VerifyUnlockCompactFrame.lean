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

/-- Only the receiver, the helper's 56-byte frame, the nested link
and the full nested scratch range can change inside CompactSize. -/
def CompactFrame (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead (scratchAt compactLink) 4160 a k →
    DisjointRead writerContext 104 a k → readLE heap a k = readLE m a k

/-- The two writer ranges are inside the caller's reserved frame. -/
theorem CompactFrame.span (h : CompactFrame m heap) :
    Scan.Framed m heap (scratchAt compactLink) 4896 := by
  intro a k gap
  exact h _ _ (by simpa using gap.storeField 0 4160 (by decide))
    (gap.storeField 4792 104 (by decide))

/-- Both the CompactSize helper and its SHA writer have mapped and
executable bodies in the same memory. -/
def CompactImages (m : Memory) : Prop :=
  (Mapped coreAMD64WriteCompactSizeBase coreAMD64WriteCompactSize m ∧
    UserSpan permissions.executable coreAMD64WriteCompactSizeBase coreAMD64WriteCompactSize.size) ∧
  (Mapped coreAMD64Sha256WriteBase coreAMD64Sha256Write m ∧
    UserSpan permissions.executable coreAMD64Sha256WriteBase coreAMD64Sha256Write.size)

/-- A change inside the extended local frame preserves both linked bodies. -/
theorem CompactImages.after (h : CompactImages m)
    (frame : Scan.Framed m heap (scratchAt compactLink) 4896) :
    CompactImages heap := by
  have wr : UserSpan permissions.writable (scratchAt compactLink) 4896 :=
    writable (by decide) (by decide)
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
