import BtcLean.Impl.ISA.X86.EvalLegacyDigest
import BtcLean.Impl.ISA.X86.VerifyUnlockTrailerWitness

/-!
  # Memory through the x86-64 digest calls

    The checker owns the result buffer above SignatureHash. The live
  receiver lies below the saved guard. The service scratch lies below
  its link. These three intervals leave the saved arguments and the
  six caller words untouched.

  Checked claims:
  * The three writable intervals preserve all loaded code and the original transaction.
  * The two Finalize calls keep the saved result pointer, thread guard and selection.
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

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

/-- The destination supplied by the checker before method dispatch. -/
def digestBuffer : Word := checkerSP + 48

/-- Only the service scratch and link, SHA receiver and 32-byte
checker result may change during the two finalizations. -/
def DigestWrites (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead (scratchAt writerLink) 4104 a n →
    DisjointRead writerContext 104 a n → DisjointRead digestBuffer 32 a n →
    readLE heap a n = readLE m a n

/-- Each further step keeps the same three write intervals. -/
theorem DigestWrites.trans {other : Memory}
    (h : DigestWrites m heap) (next : DigestWrites heap other) : DigestWrites m other :=
  fun a n low ctx dst => (next _ _ low ctx dst).trans (h a n low ctx dst)

/-- A nested link changes only the final eight bytes of the first interval. -/
theorem DigestWrites.push (m : Memory) (link : Word) :
    DigestWrites m (storeLE 8 m writerLink link) := by
  intro a n low _ _
  have gap : DisjointRead writerLink 8 a n := low.storeField 4096 8 (by decide)
  exact gap.read_store ..

/-- The outer bounding interval contains all three permitted write areas. -/
theorem DigestWrites.span (h : DigestWrites m heap) :
    Scan.Framed m heap (scratchAt writerLink) 5000 := by
  intro a n gap
  exact h a n (by simpa using gap.storeField 0 4104 (by decide))
    (gap.storeField 4728 104 (by decide)) (gap.storeField 4968 32 (by decide))

/-- Both regions holding the checker fields and original transaction
are disjoint from the result buffer and the entire service frame. -/
theorem DigestWrites.caller (h : DigestWrites m heap) :
    Tokenizer.Keeps Core.Legacy.region m heap := by
  intro a inside
  have gap : DisjointRead (scratchAt writerLink) 5000 a 1 := by
    unfold Core.Legacy.region at inside
    apply separate
    · decide
    · omega
    · change 0x260c8 + 5000 ≤ a.toNat ∨ a.toNat + 1 ≤ 0x260c8
      omega
  have same := h.span _ _ gap
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The Finalize, Reset and Write images are still present. The saved
selector, destination and guard survive all three intervals. -/
theorem OutputSource.digested (h : OutputSource body i coin m) (frame : DigestWrites m heap) :
    OutputSource body i coin heap := by
  have wr : UserSpan permissions.writable (scratchAt writerLink) 5000 :=
    writable (by decide) (by decide)
  refine ⟨h.limits, h.valid, fun a inside => (frame.caller a inside).trans (h.caller a inside),
    ⟨frame.span.mapped (Eval.Payload.textAway wr h.text.2) h.text.1, h.text.2⟩,
    h.writers.after frame.span wr, h.images.after frame.span wr, ?_, ?_⟩
  · unfold DigestWrites at frame
    simpa (disch := exact separate (by decide) (by decide) (by decide)) only
      [InputFlags, frame] using h.flags
  unfold DigestWrites at frame
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only
    [frame] using h.guard

/-- The original two halves of the initial vector remain mapped at Reset. -/
theorem DigestWrites.iv (h : DigestWrites m heap)
    (loaded : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV m) :
    Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV heap :=
  h.span.mapped (separate (by decide) (by decide) (by decide)) loaded

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
