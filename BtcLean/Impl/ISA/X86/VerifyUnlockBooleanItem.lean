import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanPublish

/-!
  # The x86-64 Boolean stack item in memory

  The stack's third slot holds the canonical Script Boolean.
  A match supplies the physical byte one from the linked global.
  The empty encoding has no payload access.

  Checked claims:
  * The exact item and its length follow from the real copy.
  * Reads outside both end stores and the copied slot survive.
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

open Eval.Equal
open BtcLean.Impl.Btcd.RiscV (storeLE readByte)

/-- A comparison succeeds with a one-byte Script true and fails
with a null, empty vector. -/
def booleanBytes (yes : Bool) : List UInt8 := if yes then [1] else []

private theorem copiedHeader (yes : Bool) (m : Memory) (storage : array = headers 4) :
    Core.Output.Header (copiedBoolean m array yes) (array + 48) (booleanPtr yes)
      (booleanPtr yes) (booleanPtr yes + word yes.toNat) := by
  apply (Eval.Payload.spareInitial m _ _ _).after
  intro i hi
  have gap : DisjointRead (payload 2) 1 (array + 48) 24 := by
    rw [storage]
    exact separate (by decide) (by decide) (by decide)
  cases yes
  · rfl
  exact (gap.field i 8 hi).read_store _ _

private theorem byteCopy (heap : Memory) (src dst : Word)
    (value : readLE heap src 1 = 1) :
    storeLE 1 heap dst (readLE heap src 1) dst = 1 := by
  rw [value]
  simp [storeLE]

private theorem sameByte (m heap : Memory) (p : Word)
    (eq : readLE m p 1 = readLE heap p 1) : m p = heap p := by
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The third slot contains exactly the selected Boolean, including
the true byte copied from its separate source allocation. -/
theorem placedItem (yes : Bool) (static : BooleanData m) (storage : array = headers 4) :
    Core.Output.Holds (placedBoolean m array yes) (array + 48) (booleanPtr yes)
      (booleanPtr yes + word yes.toNat) (booleanBytes yes) := by
  have sep : DisjointRead (sp + 1984#64 + 8) 8 (array + 48) 24 := by
    rw [storage]
    exact separate (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · have width : (booleanBytes yes).length = yes.toNat := by cases yes <;> rfl
    rw [width]
    apply ((copiedHeader yes m storage).setFinish (booleanPtr yes + word yes.toNat)).after
    exact fun i hi => (sep.field i 8 hi).read_store _ _
  cases yes
  · simp [booleanBytes]
  intro i hi
  have : i = 0 := by simpa [booleanBytes] using hi
  subst i
  have low : DisjointRead (sp + 1984#64 + 8) 8 (payload 2) 1 :=
    separate (by decide) (by decide) (by decide)
  have high : DisjointRead (array + 48 + 8) 8 (payload 2) 1 := by
    rw [storage]
    exact separate (by decide) (by decide) (by decide)
  have input : DisjointRead (array + 48) 24 truthByte 1 := by
    rw [storage]
    exact separate (by decide) (by decide) (by decide)
  have byte : m truthByte = 1 := static.1.2 0 (by decide)
  have old : readLE m truthByte 1 = 1 := by rw [readByte, byte]; rfl
  have value := (Eval.Payload.sparePrepared_frame m (array + 48)
    (payload 2) 1 _ _ input).trans old
  have copied : copiedBoolean m array true (payload 2) = 1 := by
    unfold copiedBoolean shortCopy
    simp only [show Bool.toNat true = 1 from rfl, ite_true, booleanSource, booleanPtr]
    exact byteCopy _ _ (payload 2) value
  refine (sameByte (placedBoolean m array true) (copiedBoolean m array true)
    (payload 2) ?_).trans copied
  rw [placedBoolean, published, low.read_store, high.read_store]

/-- Publication preserves addresses outside the third slot,
the selected byte and the main vector's end field. -/
theorem placedReads (array : Word) (yes : Bool) (m : Memory)
    (slot : DisjointRead (array + 48) 24 a n) (buf : DisjointRead (payload 2) 1 a n)
    (main : DisjointRead (sp + 1984#64 + 8) 8 a n) :
    readLE (placedBoolean m array yes) a n = readLE m a n := by
  have endSlot : DisjointRead (array + 48 + 8) 8 a n := slot.storeField 8 8 (by decide)
  rw [placedBoolean, published, main.read_store, endSlot.read_store, copiedReads _ _ _ slot buf]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
