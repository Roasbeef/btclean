import BtcLean.Impl.ISA.X86.VerifySequencePoolHistory

/-!
  # The x86-64 reader and sized-delete replies

  In a reached history the temporary vector never grows past 520
  bytes. The reader's allocation contract itself allows larger sizes,
  so the service reserves a disjoint interval for all such requests.
  Each checked delete releases its object without changing memory.

  Checked claims:
  * Initial and replacement storage is fresh for the reader contract.
  * One service handles every reader, array and payload delete.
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

open VerifyPairExample (resumed)

/-- The first read receives fresh storage for every positive ABI request. -/
theorem firstRead (s : State) :
    Eval.Payload.Runtime permissions live respond (0 + coreAMD64EvalScriptBase) sp low s := by
  intro call _ pc _ top link n pos bound arg
  exact ⟨_, readAt pc top link arg bound, resumed _ _ _,
    reader_fresh (live := live) (cap := 0) access (fun x h => (lower x h).trans (by decide))
      (by decide) pos bound⟩

/-- Each larger reader allocation lies after the live array and prior
payloads. It stays intact through the old buffer's delete call. -/
theorem Layout.growth {h : Mark} (layout : Layout h)
    (larger : h.cap < (Core.Output.payload h.rest).length) (s : State) :
    Growth permissions (occupied live h.array h.count h.items) respond
      (0 + coreAMD64EvalScriptBase) sp low h.buf h.cap s := by
  have depth : h.items.length ≤ 1000 := by
    obtain ⟨more, seq, limit⟩ := layout.suffix
    have nonempty : more ≠ [] := by
      intro none
      rw [seq.nil_iff.mpr none] at larger
      exact Nat.not_lt_zero _ larger
    have := List.length_pos_iff.mpr nonempty
    omega
  rw [layout.slots, layout.buffer]
  intro call _ pc _ top link n grow bound arg
  refine ⟨_, readAt pc rfl link arg bound, resumed _ _ _,
    reader_fresh access (layout.earlier.belowReader depth layout.bound) layout.small grow bound,
    ?_⟩
  intro release _ _ pc' _ _ _ _ _
  exact ⟨_, deleteAt pc', resumed _ _ _, fun _ _ => rfl⟩

/-- The final reader delete leaves the live stack and caller in place. -/
theorem readerRelease (keep : Word → Prop) (s : State) :
    Eval.Payload.Releases permissions keep respond (0 + coreAMD64EvalScriptBase)
      sp buf cap s := by
  rintro call ⟨_, pc, _⟩
  exact ⟨_, deleteAt pc, resumed _ _ _⟩

/-- When the old full array moves, the checked delete resumes at its saved link. -/
theorem arrayRelease (keep : Word → Prop) (s : State) :
    StackCopy.GrowRelease permissions keep respond (0 + coreAMD64StackCopyBase)
      move (low + 16) array buf count n s := by
  rintro _ _ _ _ _ _ _ _ call ⟨_, pc, _⟩
  exact ⟨_, deleteAt pc, resumed _ _ _⟩

/-- Every reached release of a payload in order and the final release
of the entire header allocation receive the same memory-preserving reply. -/
theorem stackReleases (items : Items) (s : State) :
    StackReleases permissions live respond (0 + coreAMD64VerifyScriptBase)
      sp array count items s := by
  induction items generalizing s with
  | nil =>
    rintro _ call ⟨_, ⟨pc, _⟩, _⟩
    exact ⟨_, deleteAt pc, resumed _ _ _⟩
  | cons item rest ih =>
    obtain ⟨ptr, bytes⟩ := item
    refine ⟨?_, fun t _ _ => ih t⟩
    rintro _ call ⟨_, ⟨pc, _⟩, _⟩
    exact ⟨_, deleteAt pc, resumed _ _ _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool
