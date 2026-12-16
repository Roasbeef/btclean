import BtcLean.Impl.ISA.X86.VerifyUnlockAfterOperands

/-!
  # The locking interpreter and verifier save areas

  The interpreter keeps its caller's registers near the end of
  its local frame. The verifier's own register saves and empty backup
  lie above it with the saved P2SH bit and saved template inputs.
  The main header and error pointer can change.

  Checked claims:
  * Preserving the two save areas preserves both sets of registers
    with the return address of the actual second interpreter call.
  * All four template fields survive the same writes.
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

/-- The original locking-script and witness pointers, P2SH bit and full
flag word are the inputs of the verifier's final template dispatch. -/
def ChoiceFields (m : Memory) : Prop :=
  (readLE m (sp + 1896#64) 4).truncate 32 = 0 ∧
  (readLE m (sp + 1960#64) 4).truncate 32 = (registers 1).truncate 32 ∧
  readLE m (sp + 1928#64) 8 = registers 6 ∧
  readLE m (sp + 1952#64) 8 = witness coreAMD64VerifyScriptBase (registers 2)

/-- The interpreter can restore its actual caller, and the verifier
retains its register saves, empty backup and original template inputs. -/
def Caller (m : Memory) : Prop :=
  Saved m sp 0xc0ffee registers ∧ Backup m sp ∧
  ∃ s, EvalCall coreAMD64VerifyScriptBase sp 0x6000 registers 523 (registers 6) 2304 s ∧
    Eval.Retained permissions m sp 0x6000 (coreAMD64VerifyScriptBase + 523) s.regs ∧
    ChoiceFields m

/-- These reads exclude the callee scratch, mutable interpreter
locals, the main stack header and the error result. -/
def CallerReads (m heap : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead (scratchAt (sp - 8)) 4104 a n →
    DisjointRead sp 1784 a n → DisjointRead (sp + 1984#64) 24 a n →
    DisjointRead (registers 9) 4 a n → readLE heap a n = readLE m a n

/-- Either stack layout leaves the caller's save areas and template
choices intact when the readback outside it is unchanged. -/
theorem Caller.afterScope (h : Caller m) (deep : Bool)
    (reads : ∀ a n, Span live a n → ScratchGap deep a n →
      DisjointRead sp 1784 a n → DisjointRead (sp + 1984#64) 24 a n →
      DisjointRead (registers 9) 4 a n → readLE heap a n = readLE m a n) : Caller heap := by
  obtain ⟨saved, backup, s, call, retained, flags⟩ := h
  refine ⟨?_, ?_, s, call, ?_, ?_⟩
  all_goals simp (disch := first | exact held (by decide) |
    exact separate (by decide) (by decide) (by decide) |
    cases deep <;> exact separate (by decide) (by decide) (by decide)) only
    [Eval.Retained, Saved, Backup, ChoiceFields, reads]
  · exact saved
  · exact backup
  · exact retained
  exact flags

/-- Both return frames, template inputs and empty backup survive every
update limited to the mutable parts of the active frames. -/
theorem Caller.after (h : Caller m) (reads : CallerReads m heap) : Caller heap :=
  h.afterScope false reads

/-- The verifier's saved template arguments remain in the caller frame. -/
theorem Caller.choices (h : Caller m) : ChoiceFields m := by
  obtain ⟨_, _, _, _, _, fields⟩ := h
  exact fields

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
