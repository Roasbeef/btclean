import BtcLean.Impl.ISA.RV64.VerifyCopyNumber

/-!
  # Live storage between the RV64 base interpreter calls

  The allocator uses the caller's stack pointer. It can overwrite
  the retired interpreter frame. Its result must still be separate
  from that frame because the second interpreter will reuse it.

  Checked claims:
  * The caller, the number and its header stay live between calls.
  * A response preserving those regions followed by a save at
    offset 16 and stores into a fresh vector preserves the source
    number, verifier arguments and every protected external read.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst a : Word} {count n k : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t u : State}

/-- Between interpreter calls a live byte outside the retired
interpreter frame must retain its value. -/
def betweenCalls (live : Word → Prop) (sp x : Word) : Prop :=
  live x ∧ 1744 ≤ (x - child sp).toNat

/-- Both allocations made by the first interpreter belong to the caller. -/
def sourceLive (live : Word → Prop) (buf fresh : Word) : Word → Prop :=
  withElement (owned live buf) fresh

/-- A disjoint live range survives while the interpreter frame is free. -/
theorem betweenSpan (span : Span live a k) (apart : DisjointRead (child sp) 1744 a k) :
    Span (betweenCalls live sp) a k :=
  ⟨span.1, fun i hi => ⟨span.2 i hi, apart i hi⟩⟩

/-- The source header is live with the input number, independently
of the caller's other protected bytes. -/
theorem elementSpan {outer : Word → Prop}
    (item : StackMove.Allocation outer p fresh) : Span (withElement live fresh) fresh 24 := by
  refine ⟨item.1.2.1.1, fun i hi => .inr ?_⟩
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- The live input stack and verifier fields that must still hold
when Core asks for storage for the copied byte. -/
def CopySource (live : Word → Prop) (sp low canary : Word) (r : Nat → Word)
    (m : Memory) (n : Nat) (buf fresh : Word) (heap : Memory) : Prop :=
  readLE heap (sp + 8) 8 = 1 ∧ readLE heap sp 8 = 24 ∧
  EmptyCopy heap sp ∧ Saved heap sp canary r ∧
  Output.Header heap (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds heap fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  ∀ a k, Protected live sp low (r 15) a k → readLE heap a k = readLE m a k

/-- The number, its vector and the outer caller survive a write
confined to offset 16 and changes outside the live set. -/
theorem CopySource.after (src : CopySource live sp low canary r m n buf fresh heap)
    (pos : 0 < n) (bound : n ≤ 16) (frame : Span live sp 720)
    (childFrame : Span live (child sp) 1744)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (keep : Heap.Preserved (betweenCalls (sourceLive live buf fresh) sp) (sp + 16) 8 heap out) :
    CopySource live sp low canary r m n buf fresh out := by
  obtain ⟨flag, size, copy, saved, header, holds, protectedReads⟩ := src
  have includeLive {a : Word} {k : Nat} (h : Span live a k) :
      Span (sourceLive live buf fresh) a k := h.mono (fun _ x => .inl (.inl x))
  have outer := betweenSpan (includeLive frame) (child_apart sp)
  have words : Keeps sp 24 720 heap out := by
    intro off lo hi
    apply keep
    · simpa using outer.field off.toNat 8 hi
    · apply DisjointRead.atOffsets
      intro i
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := i.isLt
      change 8 ≤ (2 ^ 64 - 16 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
      omega
  have payload : Span (sourceLive live buf fresh) buf 1 :=
    (own live buf).mono (fun _ h => .inl h)
  have len : (Script.ScriptNum.encode n).length = 1 := by interval_cases n <;> decide +kernel
  have vector : Span (sourceLive live buf fresh) fresh 24 := elementSpan item
  have aside := (positiveApart item frame).storeField 16 8 (by decide)
  have point := (byte.1.apart frame).storeField 16 8 (by decide)
  have first : Span (betweenCalls (sourceLive live buf fresh) sp) sp 8 := by
    simpa using outer.field 0 8 (by decide)
  refine ⟨?_, ?_, ?_, saved.after (fun off lo hi => words off (by omega) hi), ?_, ?_, ?_⟩
  · exact (keep _ _ (outer.field 8 8 (by decide)) (DisjointRead.atOffsets _ (by decide))).trans flag
  · have gap : DisjointRead (sp + 16) 8 sp 8 := by
      simpa using DisjointRead.atOffsets sp (dst := 16) (src := 0)
        (width := 8) (count := 8) (by decide)
    exact (keep _ _ first gap).trans size
  · unfold Keeps at words
    simpa (disch := decide) only [EmptyCopy, words] using copy
  · simp only [Output.Header, BitVec.add_assoc] at header ⊢
    unfold Keeps at words
    simpa (disch := decide) only [words] using header
  · have vec := betweenSpan vector (positiveApart item childFrame)
    refine ⟨holds.1.after fun i hi => keep _ _ (vec.field i 8 hi) (aside.field i 8 hi), ?_⟩
    intro i hi
    exact (keep.byte (betweenSpan payload (byte.1.apart childFrame)) point (len ▸ hi)).trans
      (holds.2 i hi)
  · intro x k h
    exact (keep _ _ (betweenSpan (includeLive h.1) h.2.2.2.1)
      (h.2.2.1.storeField 16 8 (by decide))).trans (protectedReads x k h)

end BtcLean.Impl.ISA.RV64.Verify
