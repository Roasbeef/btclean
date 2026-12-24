import BtcLean.Impl.ISA.X86.VerifyUnlockCountWitness
import BtcLean.Impl.ISA.X86.EvalLegacyInputSetup
import BtcLean.Impl.ISA.X86.EvalLegacyInputCheck
import BtcLean.Impl.ISA.X86.EvalLegacyInputHash
import BtcLean.Impl.ISA.X86.EvalLegacyInputIndex
import BtcLean.Impl.ISA.Core.LegacyOutpoint
import BtcLean.Impl.ISA.Core.LegacyRecordPoint

/-!
  # The live local words of the legacy input loop

  The count, index, mode and script pointers share a small group of
  locals. The nested writers use the stack below those locals and
  update the receiver at the high end of the hash frame.

  Checked claims:
  * Every change inside the loop's three temporary regions preserves the
    caller's transaction, checked code and protected local words.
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
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

/-- The loop uses the stack below the selected index, a single saved
register slot at offset 56, and temporary storage above the method. -/
def InputFrame (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead (scratchAt compactLink) 4192 a k →
    DisjointRead (hashSP + 56) 8 a k → DisjointRead (hashSP + 72) 656 a k →
    readLE heap a k = readLE m a k

/-- With no writes every disjoint read retains its value. -/
theorem InputFrame.refl (m : Memory) : InputFrame m m := fun _ _ _ _ _ => rfl

/-- Each new loop step preserves the same disjoint reads. -/
theorem InputFrame.trans {final : Memory} (h : InputFrame m heap)
    (tail : InputFrame heap final) : InputFrame m final :=
  fun a n lo slot hi => (tail a n lo slot hi).trans (h a n lo slot hi)

/-- All loop writes fit inside the earlier hash frame enlarged by
the complete CompactSize scratch region. -/
theorem InputFrame.span (h : InputFrame m heap) :
    Scan.Framed m heap (scratchAt compactLink) 4896 := by
  intro a k gap
  exact h a k (by simpa using gap.storeField 0 4192 (by decide))
    (gap.storeField 4224 8 (by decide)) (gap.storeField 4240 656 (by decide))

/-- Every CompactSize return leaves the loop's protected words intact. -/
theorem InputFrame.compact (h : CompactFrame m heap) : InputFrame m heap := by
  intro a k lo _ hi
  have gap : DisjointRead (scratchAt compactLink) 4160 a k := by
    simpa using lo.storeField 0 4160 (by decide)
  exact h a k gap
    (hi.storeField 552 104 (by decide))

/-- A direct SHA write may replace its entire private scratch and receiver. -/
theorem WriterReceipt.inputFrame {link : Word}
    (h : WriterReceipt bytes data writerLink link scratch s y) : InputFrame s.mem y.mem := by
  intro a k lo _ hi
  exact h.frame a k (lo.storeField 64 4096 (by decide)) (hi.storeField 552 104 (by decide))

/-- Both intervals holding the original checker and transaction survive
all writes inside the enlarged hash frame. -/
theorem keepsInput (frame : Scan.Framed m heap (scratchAt compactLink) 4896) :
    Tokenizer.Keeps Core.Legacy.region m heap := by
  intro a inside
  have gap : DisjointRead (scratchAt compactLink) 4896 a 1 := by
    unfold Core.Legacy.region at inside
    apply separate
    · decide
    · omega
    · change 0x26088 + 4896 ≤ a.toNat ∨ a.toNat + 1 ≤ 0x26088
      omega
  have same := frame _ _ gap
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
