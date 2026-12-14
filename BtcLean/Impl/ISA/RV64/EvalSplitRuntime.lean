import BtcLean.Impl.ISA.RV64.EvalSplitPoint

/-!
  # RV64 service calls for a locking push

  The reader protects the inherited array. The growth helper can
  retire that array after copying its slots. Releasing the reader
  protects all items in the resulting stack.

  Checked claims:
  * The entire path retains executable text outside the private frame.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- The interpreter reads, inserts and releases exactly one reader
buffer. The occupied stack starts full and the capacity doubles. -/
def SplitRun (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp : Word) (items : Items) (old array ptr : Word) (bytes : List UInt8)
    (s t : State) : Prop :=
  ∃ buf first last,
    Allocated p (protect live items old items.length) response base sp buf bytes.length s first ∧
    Place p (retain live items buf bytes.length) response base fn old array buf ptr
      items.length items.length (2 * items.length) bytes.length first last ∧
    last.pc = base + 11122 ∧
    ViaDelete p (retained live sp (items ++ [(ptr, bytes)]) array (2 * items.length))
      response base sp buf bytes.length last t

/-- The locking script preserves every live executable image outside
the reader frame through both allocation and deletion. -/
theorem SplitRun.mapped {code : Array (BitVec 8)}
    (path : SplitRun p live response base fn sp items fresh array ptr bytes s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) (low : DisjointRead (sp + -112) 112 a code.size) :
    Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, read, place, _, _, request, _, resume⟩ := path
  unfold Allocated at read
  have start := read.mapped image ex (protectSpan span)
  have before := request.1.mapped (place.mapped start ex (retainedSpan span)) ex.2
  exact resume.2.2.mapped (retainedCaller _ _ _ span low) before

/-- The runtime supplies allocations only at reached calls, preserves
live regions through copies and releases the temporary reader. -/
structure SplitRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp : Word) (items : Items) (old : Word) (bytes : List UInt8) (start : State) :
    Prop where
  /-- The first token read can allocate fresh storage. -/
  reader : Payload.Runtime p (protect live items old items.length) response base sp start
  /-- Growth and copy services see the actual reader output. -/
  place : ∀ buf first,
    Allocated p (protect live items old items.length) response base sp buf bytes.length
      start first →
    first.pc = base + 400 →
    Heap.Fresh (protect live items old items.length) p.readable p.writable 0 0 buf bytes.length →
    InsertHeap p (retain live items buf bytes.length) response base fn old buf
      items.length items.length bytes.length first
  /-- The sized delete consumes the fresh reader and preserves the new array. -/
  release : ∀ buf first array ptr last,
    Allocated p (protect live items old items.length) response base sp buf bytes.length
      start first →
    Place p (retain live items buf bytes.length) response base fn old array buf ptr
      items.length items.length (2 * items.length) bytes.length first last →
    last.pc = base + 11122 →
    Store p live last.mem (start.regs 10) (items ++ [(ptr, bytes)]) array
      (2 * items.length) buf bytes.length →
    Releases p (retained live sp (items ++ [(ptr, bytes)]) array (2 * items.length))
      response base sp buf bytes.length last

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
