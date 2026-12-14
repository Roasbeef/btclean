import BtcLean.Impl.ISA.X86.VerifySequencePoolSupply

/-!
  # Addresses forced by the x86-64 allocation paths

  The checked links and requested sizes identify the reader, the
  header array and each data payload. The reader may either reuse
  storage or replace it and release the old allocation.

  Checked claims:
  * The whole reader path retains the count and copy import.
  * The actual header and payload replies allocate their specified slots.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t u : State} {keep : Word → Prop} {m out : Memory}
  {buf ptr array link stack base : Word} {n d cap count : Nat} {items : Items}

open Eval.Numeric (ViaNew)

/-- Each reader allocation obtains the buffer for the requested size. -/
theorem Supply.reader (h : Supply s.mem d) (bound : n ≤ 520)
    (via : ViaNew permissions keep respond coreAMD64OperatorNewBase
      (coreAMD64GetOpBase + 409) (sp - 96 - 8) (word n) ptr s t) :
    ptr = Core.SequencePool.reader n ∧ Supply t.mem d := by
  obtain ⟨call, back, trace, pc, _, _, top, ret, arg, reply, _, value, path⟩ := via
  rw [readAt pc top ret arg (by omega), Option.some.injEq] at reply
  subst back
  have now := h.path trace
  refine ⟨value.symm, ?_⟩
  exact Supply.path (s := resume call _) now path

/-- A checked header allocation reveals the new array capacity. -/
theorem Supply.headers (h : Supply s.mem d) (bound : count ≤ 2000)
    (via : ViaNew permissions keep respond coreAMD64OperatorNewBase
      (coreAMD64StackCopyBase + 540) (low + 16) (word (24 * count)) array s t) :
    array = Core.SequencePool.headers count ∧ Supply t.mem d := by
  obtain ⟨call, back, trace, pc, _, _, top, ret, arg, reply, _, value, path⟩ := via
  rw [headerAt pc top ret arg bound, Option.some.injEq] at reply
  subst back
  have now := h.path trace
  refine ⟨value.symm, ?_⟩
  exact Supply.path (s := resume call _) now path

/-- Each data allocation consumes exactly one slot at the previous depth. -/
theorem Supply.payload (h : Supply s.mem d) (depth : d ≤ 1000)
    (site : link = coreAMD64StackCopyBase + 206 ∨ link = coreAMD64EvalScriptBase + 1824)
    (via : ViaNew permissions keep respond coreAMD64OperatorNewBase link stack
      (word n) ptr s t) : ptr = Core.SequencePool.payload d ∧ Supply t.mem (d + 1) := by
  obtain ⟨call, back, trace, pc, _, _, top, ret, _, reply, _, value, path⟩ := via
  have before := h.path trace
  rw [payloadAt pc top ret site before.1, Option.some.injEq] at reply
  subst back
  exact ⟨value.symm, (before.give depth).path path⟩

private theorem afterRelease (h : Supply s.mem d)
    (via : GetOp.ViaRelease permissions keep respond coreAMD64GetOpBase (sp - 96)
      buf cap ptr n s t) : Supply t.mem d := by
  unfold GetOp.ViaRelease at via
  split at via
  · exact h.path via
  obtain ⟨call, back, trace, pc, _, _, _, _, _, _, reply, _, _, path⟩ := via
  exact ((h.path trace).delete pc reply).path path

/-- At the following opcode dispatch the current reader capacity is
the larger of the old capacity and the new payload size. -/
theorem Supply.loaded {mark : Mark} {stop : Word}
    (h : Supply mark.state.mem d)
    (old : mark.buf = Core.SequencePool.reader mark.cap) (bound : n ≤ 520)
    (via : Loaded permissions live respond (0 + coreAMD64EvalScriptBase) sp low
      0x6000 stop mark buf n t) :
    buf = Core.SequencePool.reader (max mark.cap n) ∧ Supply t.mem d := by
  obtain ⟨call, ⟨loop, path, _, trace, _⟩, ⟨before, run, _, last⟩, _⟩ := via
  have start := (h.path path).path trace
  split at run
  · rename_i reuse
    rw [max_eq_left reuse]
    exact ⟨run.1.trans old, start.path (run.2.tail last)⟩
  rename_i larger
  obtain ⟨_, _, _, back, allocated, release⟩ := run
  obtain ⟨value, supplied⟩ := start.reader bound allocated
  rw [max_eq_right (by omega)]
  exact ⟨value, (afterRelease supplied release).path (.single last)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool
