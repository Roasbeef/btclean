import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanFrame

/-!
  # The active x86-64 stack after Boolean installation

  The original signature and key retain their own allocations.
  The empty top has no allocation. The third header contributes
  24 active bytes in either case.

  Checked claims:
  * Both earlier payloads remain live and unchanged.
  * The occupied end advances to 72 bytes with capacity 96.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

variable {t : State}

open Core.StackItems (headersOfReads regionSpan)
open Eval.Payload (Appended)

/-- The original two headers, their contents, ownership and full
four-slot allocation all survive the EQUALVERIFY result write. -/
theorem BooleanPlaced.pair (h : BooleanPlaced hash signature key array ptr address u alloc t)
    (old : ReleasedOperands hash signature key ptr address array fresh v out u) :
    Appended permissions live t.mem array 4 [(ptr, signature), (address, key)] := by
  obtain ⟨contents, owned, slots⟩ := old.stack.storage
  refine ⟨contents.after (headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩
  · intro i k bound
    have small : i + k ≤ 48 := bound
    have fit : i + k ≤ 96 := by omega
    have scope : Span (releaseLive array [(ptr, signature), (address, key)]) array 96 :=
      regionSpan _ slots.2.2.2.1.le
    refine h.keep old (scope.field i k fit)
      ((old.stack.apart (held (by decide))).field i k fit) ?_
      ((old.stack.apart (held (by decide))).field i k fit)
    have prefixGap : DisjointRead (array + 48) 24 array 48 := by
      simpa using DisjointRead.atOffsets array (dst := 48) (src := 0) (width := 24)
        (count := 48) (by decide)
    exact prefixGap.field i k small
  intro a k span gap
  apply h.keep old _ (gap _ _ (held (by decide))) _ (gap _ _ (held (by decide)))
  · apply Span.mono span
    intro x hx
    exact .inl (hx.imp_left Or.inl)
  exact (slots.apart span).storeField 48 24 (by decide)

/-- The interpreter's real main header describes three occupied
slots and capacity four, independent of the comparison. -/
theorem BooleanPlaced.header (h : BooleanPlaced hash signature key array ptr address u alloc t)
    (old : ReleasedOperands hash signature key ptr address array fresh v out u) :
    Core.Output.Header t.mem (sp + 1984#64) array (array + 72) (array + 96) := by
  have link : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have base : DisjointRead (sp + 1992#64) 8 (sp + 1984#64) 8 :=
    separate (by decide) (by decide) (by decide)
  have limit : DisjointRead (sp + 1992#64) 8 (sp + 1984#64 + 16) 8 :=
    separate (by decide) (by decide) (by decide)
  have area : Span live (sp + 1984#64) 24 := held (by decide)
  have slots := ((old.stack.apart area).field 48 24 (by decide)).flip
  have scope : Span (releaseLive array [(ptr, signature), (address, key)]) (sp + 1984#64) 24 :=
    area.mono fun _ live => .inl (.inl (.inl live))
  have first : readLE t.mem (sp + 1984#64) 8 = array :=
    (h.keep old (by simpa using scope.field 0 8 (by decide))
      (by simpa using link.field 0 8 (by decide))
      (by simpa using slots.field 0 8 (by decide)) base).trans old.stack.header.1
  refine ⟨first, ?_, (h.keep old (scope.field 16 8 (by decide))
    (link.field 16 8 (by decide)) (slots.field 16 8 (by decide)) limit).trans
    old.stack.header.2.2⟩
  rw [h.mem, placedBoolean, Eval.Equal.published, Btcd.RiscV.readLE_store64,
    BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
