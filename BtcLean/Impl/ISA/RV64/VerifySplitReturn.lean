import BtcLean.Impl.ISA.RV64.VerifySplitLibrary

/-!
  # Completing the occupied RV64 locking call

  Input and locking bytes were read by separate interpreter calls.
  Their chronological token list describes the two allocated slots
  checked by the top-item scan.

  Checked claims:
  * A complete locking push returns through the linked RET.
  * The protected reads at the caller refer to its original memory.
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

/-- The second evaluation grows one slot to two and returns through
the actual linked instruction after the checked allocation services. -/
def SplitPushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp fresh ptr array addr : Word) (first second : List UInt8) (s t : State) : Prop :=
  (∃ back before, Eval.Payload.Sequence.SplitRun p live response
      (bias + coreRV64EvalScriptBase) move (child sp) [(ptr, first)] fresh array addr
        second s back ∧
    CheckedTrace p back before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
    CheckedStep p before t) ∧
  Eval.Payload.Sequence.Success p live s.regs (child sp) array 2 [(ptr, first), (addr, second)]
    s.mem t

/-- The second interpreter returns the old item and one new payload. -/
theorem lockingPush
    (ctx : Eval.Payload.Sequence.Context p live s.mem s.regs bias move (child sp) guard canary
      data stop (op :: tail))
    (prior : Eval.Payload.Sequence.Inherited p live s.mem s.regs [(ptr, bytes)] fresh 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : Eval.Payload.Sequence.SplitRuntime p live response
      (bias + coreRV64EvalScriptBase) move (child sp) [(ptr, bytes)] fresh token.data s) :
    ∃ array addr t, SplitPushed p live response bias move sp fresh ptr array addr bytes
      token.data s t := by
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  obtain ⟨array, addr, back, path, last, t, trace, ret, step, post⟩ :=
    Eval.Payload.Sequence.returns_splitPush (response := response)
      ctx prior (by simp) parse pos bound (by rw [entry]; exact runtime)
  rw [entry] at path
  exact ⟨array, addr, t, ⟨back, last, path, trace, ret, step⟩, post⟩

/-- Chaining the first interpreter's protected reads with the final
return restores the caller's original view of memory. -/
theorem ThroughStack.original {ok : Bool} {code : Word} {items : StackItems.Items}
    (h : ThroughStack p remaining response base sp array n items u
      (Returned r remaining heap sp low ok code))
    (sub : ∀ x, remaining x → live x)
    (keep : ∀ x k, Protected live sp low (r 15) x k → readLE heap x k = readLE m x k) :
    ThroughStack p remaining response base sp array n items u
      (Returned r remaining m sp low ok code) := by
  obtain ⟨start, back, path, site, release, last, out, tail, ret, step,
    pc, restored, result, status, kept⟩ := h
  refine ⟨start, back, path, site, release, last, out, tail, ret, step,
    pc, restored, result, status, ?_⟩
  exact fun x k safe => (kept x k safe).trans (keep _ _ ⟨safe.1.mono sub, safe.2⟩)

end BtcLean.Impl.ISA.RV64.Verify
