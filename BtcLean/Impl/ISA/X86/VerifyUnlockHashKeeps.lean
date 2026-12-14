import BtcLean.Impl.ISA.X86.VerifyUnlockHashCopied

/-!
  # The x86-64 live slots before publishing HASH160

  The copied bytes lie beyond both original payloads. Constructing
  the new header does not disturb either prior slot or the caller.

  Checked claims:
  * The initial two slots and the interpreter's protected reads
    survive both the allocation and resolved bulk copy.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {returned alloc request stub copied ended : State} {r : Nat → Word}

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.StackItems

variable {released after : State} {a : Word} {n : Nat}

variable {keep : Word → Prop}

/-- Reads of protected bytes outside the call slot and third header
survive the replacement allocation and the bulk-copy response. -/
def DuringCopy (keep : Word → Prop) (array : Word) (m heap : Memory) : Prop :=
  ∀ a n, Span keep a n → DisjointRead (sp - 8) 8 a n →
    DisjointRead (array + 48#64) 24 a n → readLE heap a n = readLE m a n

/-- The full copy path writes within its chosen stack slot, link
and destination. The destination is outside the live set. -/
theorem Transferred.kept
    (h : Transferred signature key ptr address array fresh stub copied)
    (reserve : Recycled signature key ptr address array fresh returned request alloc)
    (transfer : AtTransfer array fresh alloc stub) :
    DuringCopy (survivors signature key ptr address array) array returned.mem copied.mem := by
  intro a n held low slot
  rw [h.abi.2.2.2.2.read held, transfer.frame _ _ low slot, reserve.frame _ _ low slot]

/-- Reads in a low caller span are protected provided the span does
not overlap the pushed link. -/
theorem DuringCopy.low
    (h : DuringCopy (survivors signature key ptr address array) array m heap)
    (slots : array = headers 4) (span : Span live a n)
    (gap : DisjointRead (sp - 8) 8 a n) :
    readLE heap a n = readLE m a n := by
  apply h _ _ (survivorSpan span) gap
  rw [slots]
  by_cases zero : n = 0
  · intro i hi
    omega
  have small := lower _ (span.2 (n - 1) (by omega))
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at small
  have := span.1
  have fit : a.toNat + n ≤ 0x4000000 := by omega
  exact separate (by decide) (by omega) (Or.inr (fit.trans (by decide)))

/-- The interpreter's original control fields and protected guard
remain available across the replacement call. -/
theorem DuringCopy.retained
    (h : DuringCopy (survivors signature key ptr address array) array m heap)
    (slots : array = headers 4) : Retained m heap := by
  have gap : DisjointRead (sp - 8) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  refine ⟨h.low slots (held (by decide)) (separate (by decide) (by decide) (by decide)), ?_⟩
  intro off n _ fit _
  apply h.low slots
  · simpa using (held (a := sp) (n := 1856) (by decide)).field off.toNat n fit
  simpa using gap.field off.toNat n fit

/-- The start and end of the two-item vector, its entire capacity,
the previous slots and both owned payloads are unchanged. -/
theorem DuringCopy.stack
    (h : DuringCopy (survivors signature key ptr address array) array m heap)
    (slots : array = headers 4)
    (stack : MainStack permissions live m sp array 4 [(ptr, signature), (address, key)]) :
    MainStack permissions live heap sp array 4 [(ptr, signature), (address, key)] := by
  have low := held (a := sp - 8) (n := 8) (by decide)
  obtain ⟨content, owned, storage⟩ := stack.storage
  have clear : DisjointRead (array + 48#64) 24 array 48 := by
    simpa using DisjointRead.atOffsets array (dst := 48) (src := 0)
      (width := 24) (count := 48) (by decide)
  refine ⟨stack.nonempty, stack.fits, stack.header.after ?_,
    content.after (headersOfReads ?_) (owned.protectedReads ?_), owned, storage⟩
  · intro i hi
    have gap : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact h.low slots ((held (by decide)).field i 8 hi) (gap.field i 8 hi)
  · intro i k fit
    have inside : i + k ≤ 96 := fit.trans (by simp)
    exact h _ _ ((regionSpan _ storage.2.1.1).field i k inside)
      ((stack.apart low).field i k inside) (clear.field i k fit)
  intro a n item away
  exact h _ _ (item.mono fun _ hx => .inl (mono (fun _ x => .inl x) hx))
    (away _ _ low) ((storage.apart item).storeField 48 24 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
