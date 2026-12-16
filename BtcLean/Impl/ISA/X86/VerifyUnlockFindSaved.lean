import BtcLean.Impl.ISA.X86.VerifyUnlockFindObjects

/-!
  # Saved arguments of the deletion scan

    The caller's link is above the 184-byte frame. The TLS guard and
  all six register spills must survive the following copy loop,
  together with the address of the first local script.

  Checked claims:
  * Both script representations survive at the comparison.
  * The saved link, guard, script pointer and registers match the caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

/-- The deletion frame holds the script pointer, guard, caller registers
and return link for this same EvalChecksig invocation. -/
def FindSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (findSP + 16) 8 = scriptCode ∧
  readLE m (findSP + 120) 8 = readLE m (0x6000 + 40) 8 ∧
  readLE m (findSP + 136) 8 = r 3 ∧ readLE m (findSP + 144) 8 = r 5 ∧
  readLE m (findSP + 152) 8 = r 12 ∧ readLE m (findSP + 160) 8 = r 13 ∧
  readLE m (findSP + 168) 8 = r 14 ∧ readLE m (findSP + 176) 8 = r 15 ∧
  readLE m (findSP + 184) 8 = coreAMD64EvalCheckSigBase + 552

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The frame excluding its return word is wholly below both local
script objects and the static loader region. -/
theorem FindMeasured.inputs
    (h : FindMeasured n last first after) (b : FindObjects hash signature buffer last.mem)
    (size : hash.length = 20) : FindObjects hash signature buffer after.mem := by
  apply b.afterFrame size
  intro a k gap
  exact h.kept _ _ (gap.storeField 96 192 (by decide))

omit supplied in
/-- At the measured comparison the actual spills agree with the caller
and the untouched guard, and the link points to EvalChecksig +552. -/
theorem FindMeasured.saved (h : FindMeasured n last first after) :
    FindSaved last.regs after.mem := by
  have link : readLE first.mem (findSP + 184) 8 = coreAMD64EvalCheckSigBase + 552 := by
    rw [h.call.mem]
    exact Scan.read_eight _ _ _
  have guard : readLE after.mem (0x6000 + 40) 8 = readLE last.mem (0x6000 + 40) 8 :=
    h.kept _ _ (separate (by decide) (by decide) (by decide))
  unfold FindSaved
  rw [guard, h.mem]
  simp (disch := first | apply separate <;> decide | fail) only
    [findFrame, initialized, Eval.CheckSig.prologue, DisjointRead.read_store, Scan.read_eight,
      link, true_and, and_true]
  exact ⟨h.call.held 3 (by decide), h.call.held 5 (by decide), h.call.held 12 (by decide),
    h.call.held 13 (by decide), h.call.held 14 (by decide), h.call.held 15 (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
