import BtcLean.Script.Interpreter.Properties
import BtcLean.Impl.ISA.RV64.VerifySplitReturn

/-!
  # The RV64 top-item decision after two script calls

  Both calls have returned. Their two tokens now describe the stack
  in insertion order. The linked verifier tests the second payload
  and destroys both elements before returning to the caller.

  Checked claims:
  * With flags clear the second payload alone determines the verdict.
  * The caller recovers the protected reads from before the first call.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {s t u : State}
  {bias base move sp low guard canary fn data stop fresh ptr buf array addr : Word}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat}
  {op : UInt8} {token : Script.Token} {tail bytes : List UInt8}

/-- The linked verifier tests the locking payload, destroys the
two-element stack and returns to the original caller. -/
theorem SplitPushed.finish {first : UInt8} {rest : List UInt8} {left : Script.Token}
    {witness : List (List UInt8)}
    (run : SplitPushed p live response bias move sp fresh ptr array addr left.data token.data s t)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (space : child sp = low + 144)
    (keep : ∀ x k, Protected live sp low (r 15) x k → readLE s.mem x k = readLE m x k)
    (resume : Continuation p live remaining (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard canary
      (selected bias r) r false witness.isEmpty false s)
    (write : Span p.writable (child sp + -112) 112)
    (release : ∀ start, CheckedTrace p t start → start.pc = bias + coreRV64VerifyScriptBase + 380 →
      StackReleases p remaining response (bias + coreRV64VerifyScriptBase) sp array 2
        [(ptr, left.data), (addr, token.data)] start) :
    let ok := Script.castToBool token.data
    ∃ u, CheckedTrace p t u ∧ ThroughStack p remaining response (bias + coreRV64VerifyScriptBase)
      sp array 2 [(ptr, left.data), (addr, token.data)] u
        (Returned r remaining m sp low ok (pushStatus ok ok)) := by
  obtain ⟨⟨_, _, path, trace, _, step⟩, post⟩ := run
  have seq : Spend.PushSequence (first :: (rest ++ op :: tail)) [left, token] :=
    .cons (Script.Interpreter.Token.read_append unlock) nonempty limit (.cons lock pos bound .nil)
  obtain ⟨u, scan, back⟩ := finishSequence seq rfl call space (m := s.mem)
    (fun _ _ _ => rfl) resume post
    (fun image ex span => CheckedTrace.mapped (trace.tail step)
      (path.mapped image ex span (Eval.writableApart write ex.2)) ex.2) release
  refine ⟨u, scan, ?_⟩
  simpa [Spend.pushTruth] using back.original resume.subset keep

end BtcLean.Impl.ISA.RV64.Verify
