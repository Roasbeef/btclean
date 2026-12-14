import BtcLean.Impl.ISA.RV64.EvalPayloadSpareMove

/-!
  # The memory result of an in-place RV64 push

  A spare slot is independent of the occupied prefix. Publishing
  the new item does not relocate any header or invalidate the
  reader buffer, which may have unused capacity of its own.

  Checked claims:
  * All earlier headers are unchanged and the new item owns the payload.
  * Live reads outside the stack end remain intact.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Spare

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp stack array slot buf ptr stop a : Word} {m heap out : Memory}
  {s t u v : State} {r regs : Nat → Word} {d count n k cap : Nat} {bytes : List UInt8}

/-- The caller retains every earlier header, the full reader
and the updated stack bounds after the checked publication. -/
structure Result (live : Word → Prop) (r : Nat → Word) (array buf ptr : Word)
    (d count cap : Nat) (bytes : List UInt8) (m out : Memory) : Prop where
  /-- The original stack base and capacity are unchanged. -/
  stack : Output.Header out (r 9) array (array + word (24 * (d + 1))) (array + word (24 * count))
  /-- The new slot contains exactly the payload at the fresh destination. -/
  top : Output.Holds out (array + word (24 * d)) ptr (ptr + word bytes.length) bytes
  /-- The preceding headers preserve their three fields. -/
  earlier : ∀ j, j < d → ∀ a b c, Output.Header m (array + word (24 * j)) a b c →
    Output.Header out (array + word (24 * j)) a b c
  /-- The reader retains its bytes and original capacity. -/
  reader : Output.Holds out (r 2 + 312) buf (buf + word cap) bytes
  /-- Only the stack finish field changes among the original live bytes. -/
  kept : Heap.Preserved live (r 9 + 8) 8 m out
  /-- The saved interpreter state, including the cursor, is unchanged. -/
  frame : ∀ i k, i + k ≤ 1744 →
    readLE out (r 2 + word i) k = readLE m (r 2 + word i) k
  /-- The array changes only within the inserted slot. -/
  arrayRead : ∀ a k, Span (withBuffer live array (24 * count)) a k →
    DisjointRead (r 9 + 8) 8 a k → DisjointRead (array + word (24 * d)) 24 a k →
      readLE out a k = readLE m a k

private theorem published_read (endGap : DisjointRead (stack + 8) 8 a k)
    (gap : DisjointRead slot 24 a k) (m : Memory) (ptr : Word) (n : Nat) :
    readLE (published m stack slot ptr n) a k = readLE m a k :=
  (endGap.read_store _ _).trans ((gap.storeField 8 8 (by decide)).read_store _ _)

/-- The two finish stores preserve the copied bytes, all earlier
headers and the caller's reader at its original capacity. -/
theorem Layout.result (env : Layout p live m base r array buf d count cap bytes)
    (fresh : Heap.Fresh (withBuffer live array (24 * count)) p.readable p.writable
      0 0 ptr bytes.length)
    (keep : Heap.Preserved (withBuffer live array (24 * count))
      (array + word (24 * d)) 24 m heap)
    (prepared : Output.Header heap (array + word (24 * d)) ptr ptr (ptr + word bytes.length))
    (data : ∀ i, ∀ hi : i < bytes.length, heap (ptr + word i) = bytes[i].toBitVec) :
    Result live r array buf ptr d count cap bytes m
      (published heap (r 9) (array + word (24 * d)) ptr bytes.length) := by
  let slot := array + word (24 * d)
  let finish := r 9 + 8
  let publishedMem := published heap (r 9) slot ptr bytes.length
  have reads (a : Word) (k : Nat) (span : Span (withBuffer live array (24 * count)) a k)
      (endGap : DisjointRead finish 8 a k) (gap : DisjointRead slot 24 a k) :
      readLE publishedMem a k = readLE m a k :=
    (published_read endGap gap heap ptr bytes.length).trans (keep a k span gap)
  have retained : Heap.Preserved live finish 8 m publishedMem :=
    fun a k span gap => reads a k (prior span) gap (env.apart span)
  have frame (i k : Nat) (fits : i + k ≤ 1744) :=
    retained _ _ (env.frame.field i k fits)
      ((env.outside.storeField 8 8 (by decide)).field i k fits)
  have aside := env.apart env.stack
  obtain ⟨here, _, _, prev⟩ := env.unused
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, retained, frame, reads⟩
  · have same := env.stackHeader.after (out := store64 heap (slot + 8) (ptr + word bytes.length))
      (fun i hi => ((aside.storeField 8 8 (by decide)).field i 8 hi |>.read_store _ _).trans
        (keep _ _ (prior (env.stack.field i 8 hi)) (aside.field i 8 hi)))
    have next := same.setFinish (slot + 24)
    rw [← Relocated.advanceSlot]
    exact next
  · exact (prepared.setFinish _).after (fun i hi =>
      ((aside.flip.storeField 8 8 (by decide)).field i 8 hi).read_store _ _)
  · intro i hi
    have gap := fresh.1.apart (prior env.stack)
    have eq := published_read ((gap.storeField 8 8 (by decide)).field i 1 (by omega))
      ((fresh.1.apart here).field i 1 (by omega)) heap ptr bytes.length
    rw [readByte, readByte] at eq
    apply Eq.trans _ (data i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  · intro j hj a b c head
    have room := env.room
    have arrayLive := bufferLive env.block
    have edge := (env.block.1.apart env.stack).storeField 8 8 (by decide)
    exact head.after fun i hi =>
      reads _ _ ((arrayLive.field (24 * j) 24 (by omega)).field i 8 hi)
        ((edge.field (24 * j) 24 (by omega)).field i 8 hi)
        ((prev.field (24 * j) 24 (by omega)).field i 8 hi)
  · exact env.reader.1.after (fun i hi =>
      retained _ _ ((env.frame.field 312 24 (by decide)).field i 8 hi)
        (((env.outside.storeField 8 8 (by decide)).field 312 24 (by decide)).field i 8 hi))
  intro i hi
  have fit := env.fits
  exact (retained.byte env.source (env.separate.storeField 8 8 (by decide)) (by omega :
    i < cap)).trans (env.reader.2 i hi)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Spare
