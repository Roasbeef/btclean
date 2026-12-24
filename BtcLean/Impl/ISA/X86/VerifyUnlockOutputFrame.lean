import BtcLean.Impl.ISA.X86.VerifyUnlockOutputImages

/-!
  # The write footprint of the output serializer

  Each nested CompactSize call may use 48 bytes more stack than a
  direct call. The caller's live locals separate this stack area from
  the SHA receiver.

  Checked claims:
  * Both calling depths preserve the caller's intervening slots.
  * The scratch, links and receiver miss every supplied transaction byte.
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

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

/-- Output writes may change the 4 KiB scratch region, both helper
frames and the receiver, preserving the intervening caller locals. -/
def OutputFrame (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead (scratchAt (countLink true)) 4216 a k →
    DisjointRead writerContext 104 a k → readLE heap a k = readLE m a k

/-- Consecutive output writes have the same two permitted regions. -/
theorem OutputFrame.trans {other : Memory}
    (h : OutputFrame m heap) (g : OutputFrame heap other) : OutputFrame m other :=
  fun a k low high => (g _ _ low high).trans (h a k low high)

/-- The combined stack and receiver lie in the full 4944-byte reservation. -/
theorem OutputFrame.span (h : OutputFrame m heap) :
    Scan.Framed m heap (scratchAt (countLink true)) 4944 := by
  intro a k gap
  exact h _ _ (by simpa using gap.storeField 0 4216 (by decide))
    (gap.storeField 4840 104 (by decide))

/-- The serializer stack ends below each of the supplied caller ranges. -/
theorem OutputFrame.caller (h : OutputFrame m heap) :
    Tokenizer.Keeps Core.Legacy.region m heap := by
  intro a inside
  have gap : DisjointRead (scratchAt (countLink true)) 4944 a 1 := by
    unfold Core.Legacy.region at inside
    apply separate
    · decide
    · omega
    · change 0x26058 + 4944 ≤ a.toNat ∨ a.toNat + 1 ≤ 0x26058
      omega
  have same := h.span _ _ gap
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The pushed eight-byte link occupies only the top of the stack range. -/
theorem OutputFrame.link (m : Memory) (link : Word) :
    OutputFrame m (storeLE 8 m writerLink link) := by
  intro a k low _
  have gap : DisjointRead writerLink 8 a k := low.storeField 4208 8 (by decide)
  exact gap.read_store ..

/-- The exact CompactSize footprint at either depth lies within the
output frame. The additional 48 bytes remain included for nested calls. -/
theorem OutputFrame.compact {nested : Bool} (h : CompactFrame m heap nested) :
    OutputFrame m heap := by
  intro a k low high
  refine h _ _ ?_ high
  cases nested
  · exact low.storeField 48 4160 (by decide)
  simpa using low.storeField 0 4160 (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
