import BtcLean.Impl.ISA.RV64.CoreCheckMemory
import BtcLean.Impl.ISA.RV64.CoreCheckerCalls
import BtcLean.Impl.ISA.RV64.CoreCheckerCopy
import BtcLean.Impl.ISA.RV64.CoreNested
import BtcLean.Impl.ISA.RV64.CoreOperand
import BtcLean.Impl.ISA.RV64.CoreTransfer
import BtcLean.Impl.ISA.RV64.CoreVectorStorage
import BtcLean.Impl.ISA.RangeOffsets

/-!
  # The memory of the RV64 ECDSA checker

  Between its calls the checker holds the saved registers, the key copy
  and the signature copy.

  Checked claims:
  * Every step that keeps to the lower part of the frame and to the
    checker's own blocks preserves them.
  * The epilogue returns the bit in the saved register S0.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)
open X86 (Slots Slots.changes Slots.keeps)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell sp back guard a : Word}
  {mine news more rs os : List (Word × Nat)} {j k n : Nat} {g : Nat → Word} {u : State}
  {post : State → Prop} {key body : List UInt8} {ok : Bool}

/-- The vector after the copy: the start, the end and the end of the
block. The block has one more byte than the contents. -/
structure Shortened (sp a : Word) (body : List UInt8) (m : Memory) : Prop where
  /-- The block is not null. -/
  some : a ≠ 0
  /-- The start. -/
  first : readLE m (sp + 8#64) 8 = a
  /-- The end. -/
  last : readLE m (sp + 16#64) 8 = a + word body.length
  /-- The end of the block. -/
  stop : readLE m (sp + 24#64) 8 = a + word (body.length + 1)
  /-- The contents. -/
  body : ShaReply.argument m a (word body.length) = body

/-- The vector survives a step that misses its fields and its block. -/
theorem Shortened.keeps (h : Shortened sp a body m) (frame : StackFrame S 61440 224 sp)
    (work : HeapWork H S base m ((a, body.length + 1) :: mine) k) (short : body.length < 2 ^ 30)
    (keep : H.Keeps rs m heap) (one : ∀ r ∈ rs, Apart r (sp + 8#64, 24))
    (two : ∀ r ∈ rs, Apart r (a, body.length + 1)) : Shortened sp a body heap := by
  have field (o : Word) (fit : (o - 8#64).toNat + 8 ≤ 24)
      (fit2 : (o + BitVec.ofNat 64 61440).toNat + 8 ≤ 61440 + 224) :
      readLE heap (sp + o) 8 = readLE m (sp + o) 8 :=
    keep.read (work.owned (r := (sp + o, 8)) ⟨S, by simp, frame.slot o 8 fit2⟩)
      (Clear.apart (r := (sp + o, 8)) fun r mem => (one r mem).mono_right (.offsets fit))
  have value : (word body.length).toNat = body.length := X86.Counts.value (by omega)
  refine ⟨h.some, (field 8 (by decide) (by decide)).trans h.first,
    (field 16 (by decide) (by decide)).trans h.last,
    (field 24 (by decide) (by decide)).trans h.stop, (keep.argument ?_ ?_).trans h.body⟩
  · rw [value]
    exact work.owned (r := (a, body.length))
      ⟨(a, body.length + 1), by simp, .head (by omega)⟩
  · rw [value]
    exact Clear.apart (r := (a, body.length)) fun r mem => (two r mem).mono_right (.head (by omega))

end BtcLean.Impl.ISA.RV64.CoreSpend
