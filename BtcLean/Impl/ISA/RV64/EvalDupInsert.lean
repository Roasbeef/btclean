import BtcLean.Impl.ISA.RV64.EvalDupGrowth

/-!
  # RV64 OP_DUP through linked stack insertion

  The temporary supplies the source to the regular growth helper.
  The original payload and temporary both stay live while the old
  array moves to a new allocation.

  Checked claims:
  * The helper allocates room for twice the original depth and separate
    storage for the appended item, moves the headers and returns.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

open Payload.Sequence (retainedSpan)
open StackCopy (beforeMove bothArrays afterMove)

variable {dest addr : Word} {heap : Memory}

variable {items : StackItems.Items} {program : List UInt8} {next : Word}

/-- The linked helper doubles capacity, appends a fresh copy and
releases the old header array, returning to the OP_DUP handler. -/
theorem Call.insert
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (h : Call p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot buf ptr
      bytes r m t items next)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (lib : Payload.AppendLibrary p live bias fn sp r m bytes.length)
    (runtime : Payload.AppendRuntime p (retain live items ptr bytes.length)
      response (bias + coreRV64EvalScriptBase) fn sp slot ptr bytes.length t items.length) :
    let base := bias + coreRV64EvalScriptBase
    let keep := retain live items ptr bytes.length
    ∃ dest addr u,
      Payload.Full.Calls p keep response base fn sp slot dest ptr addr
        items.length bytes.length t u ∧
      Heap.Fresh (beforeMove keep slot items.length)
        p.readable p.writable 0 0 dest (48 * items.length) ∧
      Heap.Fresh (bothArrays keep slot dest items.length)
        p.readable p.writable 0 0 addr bytes.length ∧
      StackCopy.Grown keep t.regs (sp + -112) slot dest addr items.length t.mem bytes u := by
  have setup := h.growth ctx
  have payload : Output.Holds t.mem (t.regs 12) ptr (ptr + word bytes.length) bytes := by
    rw [h.source]
    exact h.item
  have src : Span (retain live items ptr bytes.length) ptr bytes.length :=
    StackItems.prior _ (StackItems.regionSpan _ h.fresh.2.1.1)
  have gap := (h.fresh.apart (protectSpan ctx.env.child)).flip
  obtain ⟨header, data, bulk, release⟩ := runtime
  have call : (⟨bias + coreRV64StackCopyBase, t.regs, t.mem⟩ : State) = t := by
    rw [← (copyTarget bias).1, ← h.pc]
  rw [(copyTarget bias).1] at setup header data release
  obtain ⟨dest, addr, moved, back, before, block, fresh, _, via, last, u,
    trace, ret, step, grown⟩ :=
    StackCopy.returns_growth setup payload src h.fresh.1.2.1 gap pos bound
      (by rw [call]; exact header) (by rw [call]; exact data) (h.bulk ctx lib bulk)
      (by rw [call]; exact release)
  rw [call] at before
  refine ⟨dest, addr, u, ⟨moved, back, last, ?_, ?_, trace, ret, step⟩, block, fresh, grown⟩
  · rw [(copyTarget bias).1]
    exact before
  rw [(copyTarget bias).1]
  exact via

end BtcLean.Impl.ISA.RV64.Eval.Dup
