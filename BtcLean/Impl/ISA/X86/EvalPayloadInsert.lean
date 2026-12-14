import BtcLean.Impl.ISA.X86.EvalPayloadLibrary
import BtcLean.Impl.ISA.X86.StackCopyReturn

/-!
  # The x86-64 stack insertion for the reader's payload

  The source remains live during both acquisitions and any library
  copy. Both runtime contracts start at the checked helper entry.

  Checked claims:
  * The returned element has a new header and separate data storage.
  * The checked path ends with the decoded return to EvalScript.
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

/-- The helper copies the allocated data vector into one fresh
stack element, returning to the caller's pushed link. -/
theorem insert
    (env : StackCopy.Inputs p live m regs (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6)
      (low + 16) fs canary)
    (empty : Output.Header m (regs 7) 0 0 0)
    (payload : Output.Holds m (regs 2) buf (buf + word bytes.length) bytes)
    (reader : DataAllocation live p buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (header : StackCopy.Runtime p (withBuffer live buf bytes.length) response
      (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6) (low + 16)
      ⟨bias + coreAMD64EvalScriptBase + 1094 + -0x677e6, regs, f, m, fs⟩)
    (data : StackCopy.DataRuntime p (withBuffer live buf bytes.length) response
      (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6) (low + 16) bytes.length
      ⟨bias + coreAMD64EvalScriptBase + 1094 + -0x677e6, regs, f, m, fs⟩)
    (lib : StackCopy.Bulk p (withBuffer live buf bytes.length) response bias fn
      (low + 16) bytes.length m) :
    ∃ fresh ptr t, Insertion p live response (bias + coreAMD64EvalScriptBase) fn low
        buf fresh ptr bytes.length
        ⟨bias + coreAMD64EvalScriptBase + 1094 + -0x677e6, regs, f, m, fs⟩ t ∧
      StackMove.Allocation (withBuffer live buf bytes.length) p fresh ∧
      DataAllocation (withHeader (withBuffer live buf bytes.length) fresh) p ptr bytes.length ∧
      StackCopy.Filled (withBuffer live buf bytes.length) regs (low + 16) fs fresh ptr m
        bytes t := by
  have gap := Output.narrow (reader.apart env.frame).flip (show 112 ≤ 120 by decide)
  have more : StackCopy.Inputs p (withBuffer live buf bytes.length) m regs
      (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6) (low + 16) fs canary :=
    withSource env fun _ h => .inl h
  rw [Eval.Copy.copyLocation bias] at more header data
  obtain ⟨fresh, ptr, u, calls, alloc, storage, before, t, path, ret, step, filled⟩ :=
    StackCopy.returns_payload more empty payload (bufferLive reader) reader.1.2.1 gap pos bound
      header data lib
  refine ⟨fresh, ptr, t, ⟨u, before, ?_, path, ret, step⟩, alloc, storage, filled⟩
  rw [Eval.Copy.copyLocation bias]
  exact calls

end BtcLean.Impl.ISA.X86.Eval.Payload
