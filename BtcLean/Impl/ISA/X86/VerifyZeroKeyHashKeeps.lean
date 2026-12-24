import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashStub
import BtcLean.Impl.ISA.X86.VerifyUnlockHashKeeps

/-!
  # Keeping the signature and the null key during digest copy

  The empty key remains installed while Core drops the empty copy.

  Checked claims:
  * The transfer preserves both earlier slots and the signature bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)
open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied after ended : State}
  {r : Nat → Word}

/-- The start and end of the two-item vector, its entire capacity, the
previous slots and any signature payload are unchanged. -/
theorem duringZeroKeyStack
    (h : DuringCopy (survivors signature [] (signatureSlot signature) 0 array) array m heap)
    (slots : array = Core.SequencePool.headers 4)
    (stack : ItemStack permissions live m sp array 4 (zeroKeyItems signature)) :
    ItemStack permissions live heap sp array 4 (zeroKeyItems signature) := by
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
