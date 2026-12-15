import BtcLean.Impl.ISA.X86.VerifyUnlockSigAllocated
import BtcLean.Impl.ISA.X86.EvalSignatureRelocate
import BtcLean.Impl.ISA.X86.EvalSignatureResized

/-!
  # The growth call's saved environment

    The links occupy different stack words. The allocator consumes
  the lower word. The upper one remains live for the return from
  change_capacity to the signature builder.

  Checked claims:
  * The writes through the allocation stay inside the 56-byte nested frame.
  * The guard, three saved registers and original link retain their values.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer Earlier headers reader)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned last : State}

/-- The guard, saved registers and incoming builder link are readable
at their actual offsets after growth. -/
def ResizeSaved (stub : State) (m : Memory) : Prop :=
  readLE m (resizeSP + 8) 8 = readLE m (0x6000 + 40) 8 ∧
  readLE m (resizeSP + 16) 8 = stub.regs 3 ∧
  readLE m (resizeSP + 24) 8 = stub.regs 5 ∧
  readLE m (resizeSP + 32) 8 = stub.regs 12 ∧
  readLE m (resizeSP + 40) 8 = coreAMD64BuildSignatureScriptBase + 494

/-- Both CALLs and all saves stay below the original builder frame. -/
theorem Allocated.frame
    (a : Allocated array ptr address signature key atPLT returned)
    (entry : ResizeEntry signature stub atPLT)
    (call : PayloadCall signature ptr x stub) (cap : AtCapacity signature ptr y x) :
    Scan.Framed y.mem returned.mem (resizeSP - 8) 56 := by
  intro p k gap
  have localFrame : DisjointRead (resizeSP - 8) 48 p k := fun i hi =>
    le_trans (by decide) (gap i hi)
  have high : DisjointRead (builderSP - 8) 8 p k := gap.storeField 48 8 (by decide)
  rw [a.mem, entry.request.frame _ _ localFrame, call.mem, high.read_store, cap.mem]

/-- The allocator reply preserves the spills, original link and TLS guard. -/
theorem Allocated.saved
    (a : Allocated array ptr address signature key atPLT returned)
    (entry : ResizeEntry signature stub atPLT)
    (call : PayloadCall signature ptr x stub) (large : 27 < signature.length) :
    ResizeSaved stub returned.mem := by
  have link : readLE stub.mem (resizeSP + 40) 8 = coreAMD64BuildSignatureScriptBase + 494 := by
    rw [call.mem, bodyLink, ite_eq_right (by omega)]
    exact Scan.read_eight _ _ _
  rw [a.mem, entry.request.mem, ResizeSaved, call.tls]
  simp (disch := first | apply separate <;> decide | fail) only
    [resizeFrame, resizeSaves, DisjointRead.read_store, Scan.read_eight, link, true_and]

/-- Writes to the new allocation and the local object preserve the active saves. -/
theorem ResizeSaved.keep {heap : Memory} (saved : ResizeSaved stub m)
    (same : ∀ a k, DisjointRead pushObject 32 a k → DisjointRead signatureBuffer 784 a k →
      readLE heap a k = readLE m a k) : ResizeSaved stub heap := by
  unfold ResizeSaved
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only [same]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
