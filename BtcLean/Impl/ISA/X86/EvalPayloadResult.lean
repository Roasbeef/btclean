import BtcLean.Impl.ISA.X86.EvalPayloadRelease

/-!
  # The caller's stack and external reads after x86-64 cleanup

  The reader and fresh copy can have equal contents but use
  different allocations. Only the reader's allocation is released.

  Checked claims:
  * The new stack header and all copied data survive sized delete.
  * Live reads outside both frames and the stack see the specified writes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)

/-- Stack insertion preserves the caller's live memory outside the
helper's stack and the destination object. -/
def Copied (live : Word → Prop) (low stack : Word) (m out : Memory) : Prop :=
  ∀ a j, Span live a j → DisjointRead (low + 16) 112 a j → DisjointRead stack 24 a j →
    readLE out a j = readLE m a j

/-- The one-element stack owns the token bytes. The only externally
visible writes to other live data update the execution data and status. -/
def Result (live : Word → Prop) (r : Nat → Word) (sp low err fresh ptr : Word)
    (bytes : List UInt8) (m out : Memory) : Prop :=
  Output.Header out (r 7) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds out fresh ptr (ptr + word bytes.length) bytes ∧
    Numeric.Effects live r low sp err m out

/-- The incoming delete link occupies the last eight bytes below the interpreter. -/
theorem linkAway (top : sp = low + 136) (gap : DisjointRead low 136 a k) :
    DisjointRead (sp - 8) 8 a k := by
  rw [top, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact gap.storeField 128 8 (by decide)

/-- The release keeps every live range outside the nested stack. -/
theorem priorRead
    (kept : Heap.Preserved (retained live low fresh ptr n) (sp - 8) 8 m out)
    (top : sp = low + 136) (span : Span live a k) (gap : DisjointRead low 136 a k) :
    readLE out a k = readLE m a k :=
  kept _ _ (retainPrior _ _ _ span (gap.storeField 16 112 (by decide))) (linkAway top gap)

/-- Success stores and the release cannot change the caller's stack,
either of the two new allocations, or other protected caller data. -/
theorem resultAfter {mem final : Memory}
    (env : Inputs p live m r base sp low fs err canary data k)
    (before : Framed (pending err (r 9) m) heap sp 1848) (read : Kept live low sp heap mem)
    (keep : Copied live low (r 7) mem out)
    (header : Output.Header out (r 7) fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds out fresh ptr (ptr + word bytes.length) bytes)
    (reader : DataAllocation live p buf bytes.length)
    (alloc : StackMove.Allocation (withBuffer live buf bytes.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live buf bytes.length) fresh)
      p ptr bytes.length)
    (kept : Heap.Preserved (retained live low fresh ptr bytes.length) (sp - 8) 8
      (reportSuccess (increment out sp) err) final) :
    Result live r sp low err fresh ptr bytes m final := by
  have res := env.reserved
  have copy := env.copy
  have frame := res.frame.field 108 4 (by decide)
  have slot : Span live (sp - 8) 8 := by
    rw [linkAt copy.depth]
    exact copy.frame.field 112 8 (by decide)
  have elem : StackMove.Allocation live p fresh := freshPrior alloc fun _ h => .inl h
  have vec : DataAllocation live p ptr bytes.length :=
    freshPrior storage fun _ h => .inl (.inl h)
  obtain ⟨head, payload, _, _⟩ := retainStack (low := low) alloc storage reader
  have same {a : Word} {j : Nat} (span : Span (retained live low fresh ptr bytes.length) a j)
      (link : DisjointRead (sp - 8) 8 a j) (count : DisjointRead (sp + 108#64) 4 a j)
      (safe : err ≠ 0 → DisjointRead err 4 a j) :
      readLE final a j = readLE out a j :=
    (kept _ _ span link).trans (final_read count safe)
  refine ⟨header.after ?_, ⟨item.1.after ?_, ?_⟩, ?_⟩
  · intro i hi
    exact (priorRead kept copy.depth (copy.output.1.field i 8 hi)
      (copy.output.2.2.2.field i 8 hi)).trans
      (final_read ((res.away.flip.storeField 108 4 (by decide)).field i 8 hi)
        fun h => (res.status h).2.field i 8 hi)
  · intro i hi
    exact same (head.field i 8 hi) ((elem.apart slot).flip.field i 8 hi)
      ((elem.apart frame).flip.field i 8 hi)
      fun h => (elem.apart (res.status h).1).flip.field i 8 hi
  · intro i hi
    have fit : i + 1 ≤ bytes.length := by omega
    have eq := same (payload.field i 1 fit) ((vec.apart slot).flip.field i 1 fit)
      ((vec.apart frame).flip.field i 1 fit)
      fun h => (vec.apart (res.status h).1).flip.field i 1 fit
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    apply Eq.trans _ (item.2 _ hi)
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  intro a j span gap parent away
  rw [priorRead kept copy.depth span gap]
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ j := by omega
  have addr := span.field i 1 fits
  have below := gap.field i 1 fits
  have above' := parent.field i 1 fits
  have eq : readLE (increment out sp) (a + word i) 1 =
      readLE (pending err (r 9) m) (a + word i) 1 := by
    rw [increment, (above'.storeField 108 4 (by decide)).read_store,
      keep _ _ addr (below.storeField 16 112 (by decide)) (away.field i 1 fits),
      read.external addr below above', before _ _ above']
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Eval.Payload
