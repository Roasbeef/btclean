import BtcLean.Impl.ISA.RV64.VerifyDupReturn

/-!
  # The truth test after the RV64 OP_DUP return

  The two stack entries match two copies of the unlocking token.
  This list describes the resulting bytes for the top-item scan.
  The checked path to that stack executes the single locking opcode.

  Checked claims:
  * With flags clear the copied bytes decide the verdict.
  * Destruction of the new stack preserves the original caller.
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

/-- The linked verifier tests the duplicate, destroys the
two-element stack and returns to the original caller. -/
theorem DupPushed.finish {first : UInt8} {rest : List UInt8} {left : Script.Token}
    {witness : List (List UInt8)}
    (run : DupPushed p live response bias move sp fresh ptr array addr left.data s t)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (space : child sp = low + 144)
    (keep : ∀ x k, Protected live sp low (r 15) x k → readLE s.mem x k = readLE m x k)
    (resume : Continuation p live remaining (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard canary
      (selected bias r) r false witness.isEmpty false s)
    (write : Span p.writable (child sp + -112) 112)
    (release : ∀ start, CheckedTrace p t start → start.pc = bias + coreRV64VerifyScriptBase + 380 →
      StackReleases p remaining response (bias + coreRV64VerifyScriptBase) sp array 2
        [(ptr, left.data), (addr, left.data)] start) :
    let ok := Script.castToBool left.data
    ∃ u, CheckedTrace p t u ∧ ThroughStack p remaining response (bias + coreRV64VerifyScriptBase)
      sp array 2 [(ptr, left.data), (addr, left.data)] u
        (Returned r remaining m sp low ok (pushStatus ok ok)) := by
  obtain ⟨⟨_, _, path, trace, _, step⟩, post⟩ := run
  have seq : Spend.PushSequence (first :: (rest ++ first :: rest)) [left, left] :=
    .cons (Script.Interpreter.Token.read_append unlock) nonempty limit
      (.cons unlock nonempty limit .nil)
  obtain ⟨u, scan, back⟩ := finishSequence seq rfl call space (m := s.mem)
    (fun _ _ _ => rfl) resume post
    (fun image ex span => CheckedTrace.mapped (trace.tail step)
      (path.mapped image ex span (Eval.writableApart write ex.2)) ex.2) release
  refine ⟨u, scan, ?_⟩
  simpa [Spend.pushTruth] using back.original resume.subset keep

end BtcLean.Impl.ISA.RV64.Verify
