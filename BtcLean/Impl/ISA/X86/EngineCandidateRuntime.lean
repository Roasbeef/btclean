import BtcLean.Impl.ISA.Spend.CandidateStorage
import BtcLean.Impl.ISA.X86.EngineCandidateImage

/-!
  # The scanner and constructor runtime on x86-64

  A failed push may box an error before the scanner returns false.
  The constructor then boxes its own error. Both conversions use
  the incoming error pointer and preserve the caller's live bytes.

  Checked claims:
  * One responder supplies the engine, the two nested helper calls
    and the final copy without assuming a verdict.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Tokenizer TokenizerImages SpendImages Spend.Malformed
open NewEngine
open RV64.EngineWitness (old live window initial copyError)

set_option maxRecDepth 32768

/-- The conversion leaves room for the string and the current stack.
Other requests use the same helpers as the ordinary parser. -/
def reply (s : State) : Option State :=
  if s.pc = btcdAMD64ConvTBase then
    let dst := boxAddress (s.regs 4) (readLE s.mem (s.regs 3 + 8) 8)
    some (resume s dst (copyError s.mem (s.regs 3) dst))
  else Malformed.reply s

variable {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- The engine allocation checks the actual request and returns a
fresh, zeroed engine before the scanner runs. -/
theorem allocation : ObjectRuntime permissions live reply
    ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ old (r 14) fs
      (btcdAMD64NewEngineBase + 261) btcdAMD64EngineTypeBase btcdAMD64EngineType 440 := by
  intro s _ call
  refine ⟨_, ?_, resumes _ _ _, allocate initial (by decide) (by decide)⟩
  rw [reply, ite_eq_right (by rw [call.1]; decide), Malformed.reply, ite_eq_left call.1]
  exact engineReply call

/-- The nested failures and final constructor conversion both preserve
their specified regions and return the values passed to the helpers. -/
theorem responses {data cap : Word} {sig : List UInt8} :
    PushResponses permissions live protect reply old fs m r f data cap sig := by
  intro vm start _
  constructor
  · intro s _ stack _ _ _ _ _ why
    constructor
    · intro pc _ _ _ input
      obtain ⟨keep, made⟩ := concatenate readable s.mem input
      rw [reply, ite_eq_right (by rw [pc]; decide), Malformed.reply,
        ite_eq_right (by rw [pc]; decide), ite_eq_left pc]
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keep⟩, made⟩
    · intro pc _ _ _ _ _ ptr len storage _ value
      obtain ⟨keep, boxed⟩ := convert readable storage value
      have low : (s.regs 4).toNat < 0x4000000 := by rw [stack]; decide
      rw [reply, ite_eq_left pc]
      simp only [boxAddress, ite_eq_left low, value.2.1]
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keep⟩, boxed⟩
  · intro t _ _ s _ pc _ _ _ _ _ _
    obtain ⟨keep, copy⟩ := copyBox readable s.mem (s.regs 4) (s.regs 3)
    rw [reply, ite_eq_left pc]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keep⟩, copy⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Candidate
