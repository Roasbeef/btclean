import SailVerifyKeyHashEnter

/-!
  # Paired RV64 publication of the hash buffer

  The linked caller clears the first byte. Its resolved import
  clears the remaining nineteen. This keeps the constructor's
  executable images available across that exact service.

  Checked claims:
  * Both checked segments through the import stub pair with Sail.
  * The original responder writes only the requested tail and
    resumes at the measured link with every image preserved.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open Core.SequencePool (reader)

/-- The caller and the import stub reach a writable 19-byte request.
The same pool response returns to the interpreter after that fill. -/
def TailPath (out back : State) : Prop :=
  ∃ stub entry,
    PairedPath out stub ∧ stub.pc = coreRV64MemsetPLTBase ∧
    PairedPath stub entry ∧ entry.pc = fill ∧
    entry.regs 1 = coreRV64EvalScriptBase + 1746 ∧ entry.regs 10 = reader 20 + 1 ∧
    entry.regs 11 = 0 ∧ entry.regs 12 = 19 ∧
    Span permissions.writable (entry.regs 10) 19 ∧ (entry.regs 2).toNat % 16 = 0 ∧
    respond entry = some back ∧ back.pc = entry.regs 1 ∧ back.regs = entry.regs ∧
    back.mem = storeLE 19 entry.mem (entry.regs 10) 0

/-- Pairing the linked caller and stub retains the exact service
return, and all executable images stay loaded across the fill. -/
theorem tailPath {out back : State} (images : Loaded permissions Images out.mem)
    (run : Tail out back) : TailPath out back ∧ Loaded permissions Images back.mem := by
  obtain ⟨stub, entry, path, plt, route, target, ra, dst, zero, size, span, stack,
    reply, _⟩ := run
  obtain ⟨first, calls⟩ := paired images (checked path)
  obtain ⟨second, imports⟩ := paired first (checked route)
  have exactReply := VerifySequencePool.fillTail target zero size
  have result := Option.some.inj (reply.symm.trans exactReply)
  subst back
  refine ⟨⟨stub, entry, calls (by rw [plt]; decide), plt, imports (by rw [target]; decide),
    target, ra, dst, zero, size, span, stack, exactReply, rfl, rfl, rfl⟩, ?_⟩
  intro a code part
  obtain ⟨ex, mapped, cert⟩ := second a code part
  refine ⟨ex, ?_, cert⟩
  intro i hi
  exact (span.store_outside (permissions.protectedCode _ (ex.2.2 i hi)) _ _).trans (mapped i hi)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.tailPath

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
