import BtcLean.Impl.ISA.RV64.VerifySuffixSetup
import BtcLean.Impl.ISA.RV64.VerifySuffixRuntime
import BtcLean.Impl.ISA.RV64.VerifySuffixCleanup
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureRelease

/-!
  # The RV64 verification path after complete pushes and a failed read

  Checked claims:
  * The first interpreter returns to offset 224 after the failed read.
  * The verifier reaches the main destructor without a locking call.
    It returns through the original link after releasing all payloads.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full

open BtcLean.Impl.Btcd.RiscV
open SpendImages EvalImages Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live frames bounded)
open Flagged (registers)
open BtcLean.Script (Flags Token)

set_option maxRecDepth 65536

/-- The checked path includes both fills, the complete interpreter
execution and return, each sized delete and the original verifier return. -/
def SuffixRun (r : Nat → Word) (m : Memory) (sig : List UInt8) (out : State) : Prop :=
  let base := coreRV64VerifyScriptBase
  ∃ s array capacity items back t,
    Memset.Via permissions fill respond [sp + 217, sp + 258] ⟨base, r, m⟩ s ∧
    EvalCall base sp 0x6028 r 224 (r 10) 216 s ∧
    Eval.Payload.Suffix.Run permissions live respond 0 0x5300 (child sp)
      s array capacity items back ∧
    items.map Prod.snd = (Token.readAll sig).map Token.data ∧
    Returns permissions back (· = t) ∧
    Eval.Payload.Suffix.Failed permissions live s.regs (child sp) array capacity items s.mem t ∧
    TruncatedSuffix.ThroughMain permissions live respond base sp array capacity items t (· = out)

variable [supplied : Core.CallerMemory (BitVec 64)] {sig pk : List UInt8}

/-- The full unlocking buffer can contain between one and 1,000
complete positive pushes before a truncated token. The verifier returns
false and reports status 15 after releasing exactly the occupied stack. -/
theorem suffixReturn (flags : Flags) (short : sig.length ≤ 10000) (small : pk.length ≤ 10000)
    (pos : 1 ≤ (Token.readAll sig).length) (limit : (Token.readAll sig).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll sig, 0 < t.data.length ∧ t.data.length ≤ 520)
    (bad : ¬ Spend.Parses sig) :
    ∃ out, SuffixRun (registers flags) (memory sig pk) sig out ∧
      Returned (registers flags) live (memory sig pk) sp low false 15 out := by
  obtain _ | ⟨op, rest⟩ := sig
  · exact (bad Spend.parses_nil).elim
  let r := registers flags
  have copy := suffixResources short small flags
  have obj := loaded short small
  have env := environment short small
  obtain ⟨s, path, call, intact⟩ :=
    reachSig (bias := 0) (r := r) obj frames env VerifySequencePool.fills (ready short small)
      rfl (Flagged.masks flags).2.1
  have setup := suffixSetup short small call intact
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨0 + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have safe : s.regs 16 ≠ 0 → DisjointRead (child sp + -112) 112 (s.regs 16) 4 := by
    rw [call.2.2.2.2.2.2.2.2.1, show r 15 = 0x4000 from rfl]
    exact fun _ => away (by decide)
  obtain ⟨array, count, items, back, run, order, before, t, trace, ret, step, result⟩ :=
    Eval.Payload.Suffix.returns_suffix setup bad rfl bounds pos limit safe
      (response := respond) (VerifySequencePool.suffixRuntime bounded _ _ bounds limit)
      (fun _ _ _ _ _ _ => VerifySequencePool.releases _ _ _ _ _)
  rw [entry] at run
  have nonempty : items ≠ [] := by
    have eq := congrArg List.length order
    rw [List.length_map, List.length_map] at eq
    exact List.ne_nil_of_length_pos (by omega)
  obtain ⟨start, endAt, branch, dest, deleted, last, out, final, link, returned, frame⟩ :=
    TruncatedSuffix.finishFailed (low := low) copy obj frames env rfl
      (by change (0x6200 : Word) &&& ~~~1 = 0x6200; decide)
      call intact (by decide) (away (by decide)) result nonempty
      (fun image ex span => CheckedTrace.mapped (trace.tail step)
        (run.mapped image ex span (Eval.writableApart copy.copy.write ex.2)) ex.2)
      (response := respond) (VerifySequenceFixture.releases array count items)
  exact ⟨out, ⟨s, array, count, items, back, t, path, call, run, order,
    ⟨before, t, trace, ret, step, rfl⟩, result, start, endAt, branch, dest, deleted,
    last, out, final, link, returned, rfl⟩, frame⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full
