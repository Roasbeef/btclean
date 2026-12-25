import BtcLean.Impl.ISA.X86.FrameRelease
import BtcLean.Impl.ISA.X86.WitnessScriptInterpret

/-!
  # The return from ExecuteWitnessScript on x86-64

  The caller gets one byte and a status word.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked

/-- The state of the caller after ExecuteWitnessScript. -/
structure ExecuteDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (C : ExecuteCall) (mine : List (Word × Nat)) (k : Nat)
    (value status : Word) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (C.sp + 160#64) fs C.g C.back v
  /-- The return value, which is one byte. -/
  value : (v.regs 0).truncate 8 = value.truncate 8
  /-- The status word. -/
  status : readLE v.mem C.err 4 = status
  /-- The storage. -/
  work : HeapWork H S base v.mem mine k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H (executeShape.range C.sp :: C.rest) start v.mem news

end BtcLean.Impl.ISA.X86.Witness
