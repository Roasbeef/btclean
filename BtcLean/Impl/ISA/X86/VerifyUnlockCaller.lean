import BtcLean.Impl.ISA.X86.VerifyUnlockAfterOperands

/-!
  # The locking interpreter and verifier save areas

  The interpreter keeps its caller's registers near the end of
  its local frame. The verifier's own register saves and empty backup
  lie above it. The main header and error pointer can change.

  Checked claims:
  * Preserving the two save areas preserves both sets of registers
    with the return address of the actual second interpreter call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry : State}

/-- The interpreter can restore its actual caller, and the verifier
retains its incoming register saves and empty secondary stack. -/
def Caller (m : Memory) : Prop :=
  Saved m sp 0xc0ffee registers ∧ Backup m sp ∧
  ∃ s, EvalCall coreAMD64VerifyScriptBase sp 0x6000 registers 523 (registers 6) 2304 s ∧
    Eval.Retained permissions m sp 0x6000 (coreAMD64VerifyScriptBase + 523) s.regs

/-- These reads exclude the callee scratch, mutable interpreter
locals, the main stack header and the error result. -/
def CallerReads (m heap : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead (scratchAt (sp - 8)) 4104 a n →
    DisjointRead sp 1784 a n → DisjointRead (sp + 1984#64) 24 a n →
    DisjointRead (registers 9) 4 a n → readLE heap a n = readLE m a n

/-- Both return frames and the empty backup survive every
update limited to the mutable parts of the active frames. -/
theorem Caller.after (h : Caller m) (reads : CallerReads m heap) : Caller heap := by
  obtain ⟨saved, backup, s, call, retained⟩ := h
  unfold CallerReads at reads
  refine ⟨?_, ?_, s, call, ?_⟩
  all_goals simp (disch := first | exact held (by decide) |
    exact separate (by decide) (by decide) (by decide)) only
    [Eval.Retained, Saved, Backup, reads]
  · exact saved
  · exact backup
  exact retained

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
