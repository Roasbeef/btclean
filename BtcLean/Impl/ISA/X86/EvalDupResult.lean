import BtcLean.Impl.ISA.X86.EvalDupInherited

/-!
  # Retaining both x86-64 duplicates through the success writes

  The position increment and success code both miss the allocated
  array and its two payloads. The first payload stays in place.

  Checked claims:
  * The two-item stack owns all three live allocations.
  * The caller observes only the stated status and record writes
    outside the interpreter and helper frames and stack header.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

open Payload (withBuffer FullCalls)
open StackCopy (bothArrays afterMove)

open Payload (Inputs Appended)
open Payload.Split (Prior)
open StackItems (withItems)

/-- After reporting interpreter success, the main stack still
owns both slots and both independent copies of the same bytes. -/
theorem Pair.stored
    (pair : Pair (r 7) array buf fresh bytes out)
    (space : Room p (withItems live [(buf, bytes)]) array fresh bytes.length)
    (prior : Prior p live m r low err old 1 [(buf, bytes)])
    (res : Numeric.LiveExit live base sp (r 7) err) :
    let final := reportSuccess (increment out sp) err
    Output.Header final (r 7) array (array + 48) (array + 48) ∧
      Appended p live final array 2 [(buf, bytes), (fresh, bytes)] := by
  have both : StackItems.Contents out array [(buf, bytes), (fresh, bytes)] := by
    intro i hi
    change i < 2 at hi
    interval_cases i
    · rw [show word (24 * 0) = 0#64 from rfl, BitVec.add_zero]
      exact pair.2.1
    exact pair.2.2
  obtain ⟨owned, alloc⟩ := prior.stored.2.1.appendWithArray
    prior.stored.2.1.head.1 space.1 space.2
  have index := res.frame.field 108 4 (by decide)
  refine ⟨pair.1.after ?_, both.after (StackItems.headersOfReads ?_) ?_, owned, alloc⟩
  · intro i hi
    exact final_read ((res.away.flip.storeField 108 4 (by decide)).field i 8 hi)
      (fun nz => (res.status nz).2.field i 8 hi)
  · intro i j hi
    exact final_read ((alloc.apart (StackItems.prior _ index)).flip.field i j hi)
      fun nz => (alloc.apart (StackItems.prior _ (res.status nz).1)).flip.field i j hi
  exact owned.protectedReads fun _ _ _ gap =>
    final_read (gap _ _ index) fun nz => gap _ _ (res.status nz).1

/-- Framing the token read and both copies gives the expected
record and status writes on every other live caller read. -/
theorem Effects.returned
    (kept : Effects (withItems live [(buf, bytes)]) low sp (r 7) heap out)
    (read : AfterRead r m heap sp err) (layout : sp = low + 136) :
    Numeric.Effects live r low sp err m (reportSuccess (increment out sp) err) := by
  intro a j span gap parent away
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ j := hi
  have above := parent.field i 1 fits
  have below := gap.field i 1 fits
  have eq : readLE (increment out sp) (a + word i) 1 =
      readLE (pending err (r 9) m) (a + word i) 1 := by
    rw [increment, (above.storeField 108 4 (by decide)).read_store]
    exact (kept _ _ (StackItems.prior _ (span.field i 1 fits))
      (below.storeField 16 120 (by decide)) (above.storeField 736 24 (by decide))
      (away.field i 1 fits)).trans (read _ _ (Numeric.childGap layout below) above)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Eval.Dup
