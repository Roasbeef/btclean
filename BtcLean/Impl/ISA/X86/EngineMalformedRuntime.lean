import BtcLean.Impl.ISA.X86.EngineParseRejected
import BtcLean.Impl.ISA.X86.EngineResponderRegions
import BtcLean.Impl.ISA.Spend.MalformedStorage

/-!
  # A runtime for the x86-64 btcd parser rejection

  The two object requests use the constructor allocator. The remaining
  requests concatenate the actual string arguments and copy the error
  value from the caller's stack. No request supplies a verdict.

  Checked claims:
  * Both typed constructor allocations have fresh storage.
  * The same responder meets the tokenizer contracts for every
    permitted description and every three-word error at the call.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Malformed

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Tokenizer TokenizerImages SpendImages Spend.Malformed
open NewEngine
open RV64.EngineWitness (old live window initial copyError)

set_option maxRecDepth 32768

/-- Dispatch on the linked entry. Concatenation returns the address
and length of the new string. Conversion reads its source pointer
from the error passed to the actual helper. -/
def reply (s : State) : Option State :=
  if s.pc = btcdAMD64NewObjectBase then respond s
  else if s.pc = btcdAMD64ConcatString4Base then
    let parts := Next.strings s.regs
    let t := resume s (window 5) (VerifyMessage.write s.mem (window 5) parts)
    some { t with regs := fun j => if j = 3 then word (messageSize parts) else t.regs j }
  else if s.pc = btcdAMD64ConvTBase then
    let dst := target (readLE s.mem (s.regs 3 + 8) 8)
    some (resume s dst (copyError s.mem (s.regs 3) dst))
  else none

variable {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- The first two calls allocate the engine and the pair of scripts
with the same address and separation guarantees as on success. -/
theorem allocations : Objects permissions live reply old fs r f m := by
  constructor
  · intro s _ call
    refine ⟨_, ?_, resumes _ _ _, allocate initial (by decide) (by decide)⟩
    rw [reply, ite_eq_left call.1]
    exact engineReply call
  · intro vm t via s _ call
    obtain ⟨u, v, _, first, answer, _, ptr, _⟩ := via
    rw [reply, ite_eq_left first.1, engineReply first] at answer
    cases answer
    have addr : vm = window 0 := ptr.symm
    rw [addr]
    refine ⟨_, ?_, resumes _ _ _,
      allocate (initial.add (by decide) (by decide)) (by decide) (by decide)⟩
    rw [reply, ite_eq_left call.1]
    exact pairReply call

/-- The mapped calls concatenate the supplied strings and box the
three supplied error words without changing any protected byte. -/
theorem responses : ErrorResponses permissions live protect reply old fs r f m := by
  intro vm pair start _ _ s _ _ _ _ _ _ _ why
  constructor
  · intro pc _ _ _ input
    obtain ⟨keep, made⟩ := concatenate readable s.mem input
    rw [reply, ite_eq_right (by rw [pc]; decide), ite_eq_left pc]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keep⟩, made⟩
  · intro pc _ _ _ _ _ ptr len storage _ value
    obtain ⟨keep, boxed⟩ := convert readable storage value
    rw [reply, ite_eq_right (by rw [pc]; decide),
      ite_eq_right (by rw [pc]; decide), ite_eq_left pc, value.2.1]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keep⟩, boxed⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Malformed
