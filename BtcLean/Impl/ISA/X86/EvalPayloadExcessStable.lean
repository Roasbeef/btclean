import BtcLean.Impl.ISA.X86.EvalPayloadExcessRelease
import BtcLean.Impl.ISA.X86.EvalPayloadSequencePoint

/-!
  # The x86-64 caller across a stack-size failure

  The status write precedes the reader release. The release may
  reuse 112 bytes of scratch and its own eight-byte link. A present
  status outside that interval survives, as do the recorded cursor,
  the complete occupied stack and all caller saves.

  Checked claims:
  * All stack payloads and their allocation survive the failure.
  * Every saved register and both copies of the canary survive.
  * An error slot outside the cleanup frame retains the size error.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open GetOp (deletePC)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp low fs err canary ret data stop array buf last a : Word} {items : Items}
  {k n cap count : Nat} {response : State → Option State} {s t : State} {script : Word}

namespace Excess

open Sequence

variable {cursor : Word} {bytes : List UInt8}

/-- On return from sized delete all protected bytes outside its
pushed link agree with the memory just after error reporting. -/
abbrev Stable (live : Word → Prop) (low sp array : Word) (count : Nat) (items : Items)
    (err : Word) (heap out : Memory) :=
  Heap.Preserved (protect live low array count items) (sp - 8) 8 (report heap err) out

/-- A reserved field outside the helper frame and status is unchanged. -/
theorem Stable.read (stable : Stable live low sp array count items err heap out)
    (top : sp = low + 136) (span : Span live a n) (gap : DisjointRead low 136 a n)
    (safe : err ≠ 0 → DisjointRead err 4 a n) : readLE out a n = readLE heap a n :=
  (stable _ _ (callerSpan _ _ _ span (gap.storeField 16 112 (by decide)))
    (linkAway top gap)).trans (report_read safe)

/-- The released reader may be reused, while every data buffer and
the entire header array with its original capacity remain allocated. -/
theorem Stable.stack (stable : Stable live low sp array count items err heap out)
    (env : Inputs p live m r base sp low fs err canary data k)
    (stored : Stack p live heap array count items buf cap) :
    Appended p live out array count items := by
  have link : Span live (sp - 8) 8 := by
    rw [linkAt env.copy.depth]
    exact env.copy.frame.field 112 8 (by decide)
  have scratch : Span live (low + 16) 112 := by
    simpa using env.copy.frame.field 0 112 (by decide)
  refine (stored.after stored.reader ?_).stored
  intro a j span gap
  exact (stable _ _ (protectedSpan span (gap _ _ scratch)) (gap _ _ link)).trans
    (report_read fun nz => gap _ _ (env.reserved.status nz).1)

/-- Every field in the interpreter's private frame remains unchanged
after the failed depth check. -/
theorem Stable.field (stable : Stable live low sp array count items err heap out)
    (env : Inputs p live m r base sp low fs err canary data k)
    {prior : Memory} (exit : ExitFrame p prior base sp fs ret err r)
    (i j : Nat) (fits : i + j ≤ 1848) :
    readLE out (sp + word i) j = readLE heap (sp + word i) j :=
  stable.read env.copy.depth (env.reserved.frame.field i j (by omega))
    ((above env.copy.depth).field i j (by omega)) fun nz => (exit.out nz).2.field i j fits

/-- Error reporting and the reader release preserve the caller's
register saves, thread canary and return address. -/
theorem Stable.saved (stable : Stable live low sp array count items err heap out)
    (env : Inputs p live m r base sp low fs err canary data k)
    {prior : Memory} (exit : ExitFrame p prior base sp fs ret err r)
    (saved : Retained p heap sp fs ret r) : Retained p out sp fs ret r := by
  refine saved.after ?_ ?_ ?_
  · intro off _ hi
    simpa [word] using stable.field env exit off.toNat 8 hi
  · exact stable.read env.copy.depth env.copy.key.1 env.copy.key.2.2.2.1
      fun nz => (exit.apart nz).1
  exact stable.read env.copy.depth (env.reserved.frame.field 1848 8 (by decide))
    ((above env.copy.depth).field 1848 8 (by decide)) fun nz => (exit.apart nz).2

/-- Reporting the same stack-size error again is idempotent when
the status is absent or separate from the final helper call. -/
theorem Stable.reported (stable : Stable live low sp array count items err heap out)
    (env : Inputs p live m r base sp low fs err canary data k)
    (safe : err ≠ 0 → DisjointRead (low + 16) 120 err 4) : report out err = out := by
  by_cases empty : err = 0
  · simp [report, empty]
  have held := callerSpan array count items (env.reserved.status empty).1
    (Output.narrow (safe empty) (by decide))
  have gap : DisjointRead (sp - 8) 8 err 4 := by
    rw [linkAt env.copy.depth]
    exact (safe empty).storeField 112 8 (by decide)
  funext x
  simp only [report, empty, ↓reduceIte, storeLE]
  split
  · rename_i hit
    have eq := stable.byte held gap hit
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm err,
      BitVec.sub_add_cancel] at eq
    rw [eq]
    simp only [report, empty, ↓reduceIte, storeLE, hit]
  rfl

end Excess

end BtcLean.Impl.ISA.X86.Eval.Payload
