import BtcLean.Impl.ISA.RV64.VerifyPassNumber
import BtcLean.Impl.ISA.RV64.VerifyPositiveSpend

/-!
  # The RV64 verifier tests a number inherited from scriptSig

  An empty second interpreter has no reason to allocate or release
  a vector. Its execution data and status writes still require
  permissions and the caller must reload the actual stack item.

  Checked claims:
  * Any successful call retaining the number and the caller's live
    registers reaches the same checked stack test.
  * The empty interpreter returns true without changing the item.
  * The verifier reads the original one-byte payload and takes the
    true branch while preserving the caller and the two allocations.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (owned)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {s : State} {n : Nat}
  {bias sp guard canary fn buf fresh : Word} {live : Word → Prop}

/-- When the second interpreter preserves a positive number, its
verified return supplies the same true stack test. The reference
memory may include writes to the retired reader frame. -/
theorem testInherited {prior : Memory} (ctx : Context p s.mem bias sp (r 15) fn)
    (args : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (copy : EmptyCopy s.mem sp)
    (bit : readLE s.mem (sp + 8) 8 = 0)
    (pos : 0 < n) (bound : n ≤ 16)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (bufSafe : Outside sp (r 15) buf 1) (vecSafe : Outside sp (r 15) fresh 24)
    (header : Output.Header s.mem (sp + 56) fresh (fresh + 24) (fresh + 24))
    (holds : Output.Holds prior fresh buf (buf + 1) (Script.ScriptNum.encode n))
    (text : TemplateText p s.mem (templateLow sp) (bias + coreRV64VerifyScriptBase) verdictCode)
    (span : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (run : CheckedArrives p s (fun t => t.regs 18 = s.regs 18 ∧
      t.pc = bias + coreRV64VerifyScriptBase + 328 ∧ t.regs 10 = 1 ∧ t.regs 26 = sp + 56 ∧
      Live r sp guard t.regs ∧ readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
      Preserved sp (r 15) prior t.mem ∧ Keeps sp 56 104 s.mem t.mem ∧
      Saved t.mem sp canary r)) :
    CheckedArrives p s (fun u =>
      TopChoice (bias + coreRV64VerifyScriptBase) sp guard r s.regs u.mem true u ∧
      Preserved sp (r 15) prior u.mem ∧ readLE u.mem (sp + 8) 8 = 0 ∧
      EmptyCopy u.mem sp ∧ Saved u.mem sp canary r ∧ OneItem p u.mem sp fresh buf 1) := by
  obtain ⟨⟨pc, rs, heap⟩, trace, witness, ret, yes, vec, active, bit', keep, words, stable⟩ :=
    run
  dsimp only at ret yes witness vec active bit' keep words stable
  subst pc
  have main : Output.Header heap (sp + 56) fresh (fresh + 24) (fresh + 24) := by
    simp only [Output.Header, BitVec.add_assoc] at header ⊢
    unfold Keeps at words
    simpa (disch := decide) only [words] using header
  have data := keep.number vecSafe bufSafe pos bound holds
  obtain ⟨mapped, ex, _⟩ := truthPrefix text span
  obtain ⟨u, path, site, same, live', choice, ptr, stack⟩ :=
    positiveItem (trace.mapped mapped ex.2) ctx.read ctx.words active yes pos bound byte
      item main data ex
  have one : OneItem p heap sp fresh buf 1 := by
    have aligned := item.2.2.1
    exact ⟨singleHeader main, item.1.1, item.1.2.1, by omega, data.1.1, data.1.2.2⟩
  have ⟨_, _, _, _, _, _, _, _, _, vector, _⟩ := args
  refine ⟨u, trace.trans path, ⟨site, rfl, live', choice, ptr.trans witness,
    stack.trans (vec.trans vector.symm)⟩, ?_⟩
  rw [same]
  refine ⟨keep, bit'.trans bit, ?_, stable, one⟩
  unfold Keeps at words
  simpa (disch := decide) only [EmptyCopy, words] using copy

/-- After a positive small integer in scriptSig and an empty
locking script the verifier tests that same integer. There are
no external calls in the second interpreter or the stack test. -/
theorem numericAfterEmpty (ctx : Context p s.mem bias sp (r 15) fn)
    (env : Environment p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (args : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (empty : EmptyScript p s.mem sp (r 15) (r 11))
    (saved : Saved s.mem sp canary r) (copy : EmptyCopy s.mem sp)
    (bit : readLE s.mem (sp + 8) 8 = 0)
    (pos : 0 < n) (bound : n ≤ 16)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (bufSafe : Outside sp (r 15) buf 1) (vecSafe : Outside sp (r 15) fresh 24)
    (header : Output.Header s.mem (sp + 56) fresh (fresh + 24) (fresh + 24))
    (holds : Output.Holds s.mem fresh buf (buf + 1) (Script.ScriptNum.encode n))
    (text : TemplateText p s.mem (templateLow sp) (bias + coreRV64VerifyScriptBase) verdictCode)
    (span : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size) :
    CheckedArrives p s (fun u =>
      TopChoice (bias + coreRV64VerifyScriptBase) sp guard r s.regs u.mem true u ∧
      Preserved sp (r 15) s.mem u.mem ∧ readLE u.mem (sp + 8) 8 = 0 ∧
      EmptyCopy u.mem sp ∧ Saved u.mem sp canary r ∧ OneItem p u.mem sp fresh buf 1) := by
  exact testInherited ctx args copy bit pos bound byte item bufSafe vecSafe header holds
    text span (evaluateKeeping ctx env args empty saved (by decide) (by decide))

end BtcLean.Impl.ISA.RV64.Verify
