import BtcLean.Impl.ISA.X86.EngineWitnessHashLinks
import BtcLean.Impl.ISA.X86.ExecuteHashStore

/-!
  # The x86-64 HASH160 publication footprint

  Checked claims:
  * The digest copy and four stack stores leave both lower slots
    untouched, including all caller-protected reads and links.
  * Both the engine depth and the new slice read back exactly.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {a : Word} {n : Nat} {heap : Memory}

/-- The handler copies its returned bytes and publishes the allocation in slot two. -/
def published (heap : Memory) : Memory :=
  StackPush.write (digestTransfer heap (hashFrame + 296) (window 4))
    (window 0) (window 2) 2 (window 4) 20 20

/-- The digest copy preserves all reads within the previous windows. -/
theorem digestRead (held : RV64.Span (prior 4) a n) (heap : Memory) :
    readLE (digestTransfer heap (hashFrame + 296) (window 4)) a n = readLE heap a n :=
  digestTransfer_framed _ _ _ _ _ (digestSpace.apart held)

/-- The handler preserves earlier reads outside the stack depth and new header. -/
theorem publishedRead (held : RV64.Span (prior 4) a n)
    (depth : DisjointRead (window 0 + 296) 8 a n)
    (item : DisjointRead (StackPush.slot (window 2) 2) 24 a n) (heap : Memory) :
    readLE (published heap) a n = readLE heap a n :=
  (StackPush.read depth item _ _ _ _).trans (digestRead held heap)

/-- Publication changes no reads below the original engine allocation. -/
theorem publishedLower (held : RV64.Span (prior 0) a n) (heap : Memory) :
    readLE (published heap) a n = readLE heap a n := by
  have engine : Allocated permissions (prior 0) old (window 0) 440 :=
    allocate (fun _ h => h) (by decide) (by decide)
  have array : Allocated permissions (prior 0) old (window 2) 72 :=
    allocate (fun _ h => lt_of_lt_of_le h (by decide : (window 0).toNat ≤ (window 2).toNat))
      (by decide) (by decide)
  exact publishedRead (held.mono fun _ h =>
    lt_of_lt_of_le h (by decide : (window 0).toNat ≤ (window 4).toNat))
    ((engine.apart held).storeField 296 8 (by decide))
    ((array.apart held).storeField 48 24 (by decide)) heap

/-- The copy and publication preserve all earlier live text and script reads. -/
theorem publishedKept (kept : Core.Heap.Preserved live old 296 m heap) :
    Core.Heap.Preserved live old 296 m (published heap) :=
  fun a n held gap => (publishedLower (held.mono initial) heap).trans (kept a n held gap)

/-- Copying the result into its own allocation preserves the input header. -/
theorem installedHeader (head : SliceAt heap (window 0 + 288) (window 2) 2 1003) :
    SliceAt (digestTransfer heap (hashFrame + 296) (window 4))
      (window 0 + 288) (window 2) 2 1003 := by
  have unchanged off (fit : off + 8 ≤ 440) :=
    digestRead ((priorSpan (a := window 0) (i := 4) (n := 440) (by decide)).field off 8 fit) heap
  exact ⟨(unchanged 288 (by decide)).trans head.1, (unchanged 296 (by decide)).trans head.2.1,
    (unchanged 304 (by decide)).trans head.2.2⟩

/-- The two-slot input and spare capacity give a stack of three with the
actual twenty-byte allocation as its top entry. -/
theorem publishedHeader (head : SliceAt heap (window 0 + 288) (window 2) 2 1003) :
    SliceAt (published heap) (window 0 + 288) (window 2) 3 1003 ∧
    SliceAt (published heap) (StackPush.slot (window 2) 2) (window 4) 20 20 := by
  exact StackPush.fields (m := digestTransfer heap (hashFrame + 296) (window 4))
    (vm := window 0) (main := window 2) (d := 2) (slots := 1003)
    (installedHeader head)
    (separate (by decide) (by decide) (by decide)) (window 4) 20 20

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
