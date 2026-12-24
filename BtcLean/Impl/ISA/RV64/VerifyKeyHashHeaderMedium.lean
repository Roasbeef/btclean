import BtcLean.Impl.ISA.RV64.VerifyKeyHashHeader

/-!
  # The RV64 PUSHDATA1 signature header

  PUSHDATA1 needs a second byte. The same prevector insertion proof
  applies to a nonempty object whose suffix at the iterator is empty.

  Checked claims:
  * The second checked insertion appends exactly the low length byte.
  * The first byte, both source operands and the guard survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig script hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [room : StackRoom (BitVec 64)]

omit room in
/-- The low byte of a machine length stored at offset 29 is exactly
the one-byte length of the independent PUSHDATA1 header. -/
theorem lengthByte (m : Memory) (n : Nat) :
    storeLE 1 m (builderFrame + 29) (word n) (builderFrame + 29) = (UInt8.ofNat n).toBitVec := by
  simp only [storeLE, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_succ, ↓reduceIte,
    Nat.mul_zero, BitVec.ushiftRight_zero]
  rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
  rfl

omit room in
/-- A one-byte length on the builder stack leaves all other regions intact. -/
theorem lengthScratch (m : Memory) (n : Nat) :
    Framed m (storeLE 1 m (builderFrame + 29) (word n)) (builderFrame + 24) 8 :=
  fun _ _ gap => (gap.storeField 5 1 (by decide)).read_store _ _

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For 76 through 255 bytes the builder returns from a second nested
insertion with both the marker and the exact one-byte length. -/
theorem AtMarker.medium (h : AtMarker script signature key ptr address array b z y)
    (initial : AtInsert signature array b z) (size : script.length ≤ 10000)
    (lo : ¬ signature.length ≤ 75) (mid : signature.length ≤ 255) :
    ∃ u, AtHeader script signature array b y u := by
  have bound : signature.length ≤ 520 := by omega
  have form := Spend.signatureHeader_eq bound
  rw [ite_eq_right lo, ite_eq_left mid] at form
  have pc := h.pc
  rw [markerLink, byWidth, ite_eq_right lo, ite_eq_left mid] at pc
  have mapped := h.image.mapped size (imageIndex coreRV64BuildSignatureScriptBase)
    rfl (by decide +kernel)
  obtain ⟨v, trace, entry, link, liveAt, dst, endAt, src, mem⟩ :=
    lengthInsert mapped (executable .buildSignature (by decide +kernel)) h.regs h.count
      (signatureHeader h.store)
  rw [← pc] at trace
  have saved : Framed y.mem v.mem (builderFrame + 24) 8 := mem.symm ▸ lengthScratch _ _
  have frame : Framed y.mem v.mem builderFrame 128 :=
    fun _ _ gap => saved _ _ (gap.storeField 24 8 (by decide))
  have byte : InsertByte (v.regs 12) := by
    rw [src]
    exact ⟨access (by decide), away (by decide), away (by decide)⟩
  have image := h.image.trace trace
  have guards := initial.guard h.inserted
  obtain ⟨u, insert⟩ := insertInline (k := 1) image size entry (by rw [link]; decide) liveAt.1
    dst endAt (.inr rfl) ((frame _ _ (away (by decide))).trans h.count) byte
    ((frame _ _ (away (by decide))).trans guards.1)
    ((frame _ _ (away (by decide))).trans guards.2)
  refine ⟨u, ?_, ?_, ?_, insert.live liveAt, insert.saved (h.saved.scratch saved),
    (h.reads.trans (builderReads_frame frame)).trans insert.reads, insert.image image⟩
  · rw [HeaderSteps, byWidth, ite_eq_right lo, ite_eq_left mid]
    exact ⟨v, trace, insert⟩
  · rw [headerLink, byWidth, ite_eq_right lo, ite_eq_left mid]
    exact insert.back.1.trans link
  rw [form]
  refine inlineTwo insert.count ?_ ?_
  · have gap : DisjointRead builderFrame 128 pushObject 1 := away (by decide)
    have kept := frame.byte gap (i := 0) (by decide)
    have same : v.mem pushObject = y.mem pushObject := kept
    exact insert.first.trans (same.trans (h.first bound form))
  rw [insert.byte, mem, src]
  exact lengthByte _ _

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
