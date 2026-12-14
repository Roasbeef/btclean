import SailVerifySplitCalls

/-!
  # RV64 Core checks a push on each side of the script boundary

  Pair the two interpreter calls at the exact states returned to
  VerifyScript. The locking call starts with the unlocking payload
  and grows its one-slot array to two. The final path includes the
  truth test, destructor and the verifier's own return.

  Checked claims:
  * The checked and paired paths have the same inherited slot and
    the same state at each of the three returns.
  * The paired return retains the checked verdict, status word and
    protected caller bytes. External services use the original pool.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (Images permissions respond)
open VerifyWitness (fill)
open CoreSequence (PairedPath PairedRun cleanup)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- Both paired interpreter returns share the checked call states.
The paired verifier reaches the same final state after deleting the
two payloads and their array. -/
def PairedSpend (live remaining : Word → Prop) (sp low : Word) (r : Nat → Word)
    (m : Memory) (first second : List UInt8) (verdict : Bool) : Prop :=
  let base := coreRV64VerifyScriptBase
  let start : State := ⟨base, r, m⟩
  ∃ s t u v w out buf fresh ptr array addr,
    Memset.Via permissions fill respond [sp + 217, sp + 258] start s ∧
    PairedPath start s ∧ Verify.EvalCall base sp 0x6028 r 224 (r 10) 216 s ∧
    Verify.Pushed permissions live respond coreRV64EvalScriptBase 0x5300
      sp buf fresh ptr first s t ∧ PairedRun s (· = t) ∧
    Memset.Via permissions fill respond [sp + 345, sp + 386] t u ∧
    PairedPath t u ∧ Verify.EvalCall base sp 0x6028 r 328 (r 11) 344 u ∧
    Core.Output.Header u.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
    Core.Output.Holds u.mem fresh ptr (ptr + word first.length) first ∧
    Verify.SplitPushed permissions live respond 0 0x5300 sp fresh ptr array addr
      first second u v ∧ PairedRun u (· = v) ∧
    CheckedTrace permissions v w ∧
    Verify.ThroughStack permissions remaining respond base sp array 2
      [(ptr, first), (addr, second)] w (· = out) ∧ PairedRun v (· = out) ∧
    Verify.Returned r remaining m sp low verdict
      (Verify.pushStatus (Script.castToBool second) verdict) out

/-- Given the original linked images, a checked two-script run with
the concrete services pairs with Sail through all three returns. -/
theorem liftRun {live remaining : Word → Prop} {sp low : Word} {r : Nat → Word}
    {m : Memory} {first second : List UInt8} {verdict : Bool}
    (loaded : Loaded permissions Images m)
    (run : Verify.SplitRun permissions live remaining fill 0x5300 respond
      0 sp low 0x6028 r m first second verdict) :
    PairedSpend live remaining sp low r m first second verdict := by
  obtain ⟨s, t, u, v, w, buf, fresh, ptr, array, addr, start, call, firstRun, switch,
    next, header, item, secondRun, trace, done⟩ := run
  obtain ⟨entry, unlock, text⟩ := unlocking loaded start firstRun
  obtain ⟨resume, lock, finalText⟩ := locking text switch secondRun
  obtain ⟨dtor, back, path, pc, releases, before, out, tail, ret, step, result⟩ := done
  have same : Verify.ThroughStack permissions remaining respond coreRV64VerifyScriptBase sp
      array 2 [(ptr, first), (addr, second)] w (· = out) :=
    ⟨dtor, back, path, pc, releases, before, out, tail, ret, step, rfl⟩
  exact ⟨s, t, u, v, w, out, buf, fresh, ptr, array, addr, start, entry, call, firstRun,
    unlock, switch, resume, next, header, item, secondRun, lock, trace, same,
    cleanup finalText trace same, result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit.liftRun

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit
