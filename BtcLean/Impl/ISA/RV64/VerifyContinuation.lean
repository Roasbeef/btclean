import BtcLean.Impl.ISA.RV64.VerifyPositiveData

/-!
  # The continuation at the second RV64 interpreter call

  The caller has already saved its registers and the P2SH bit. It
  owns an empty copied stack and has selected the witness pointer.
  The interpreter may allocate twice before the verifier resumes.

  Checked claims:
  * The verifier's loaded prefix includes the entire truth test.
  * The saved guard agrees with the original after both allocations.
  * The continuation supplies every input for the remaining verifier
    code once a positive stack item has passed its truth test.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open Eval.Numeric (Success Both)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {s t u : State}
  {base eval sp low tmp guard canary witness buf fresh : Word} {enabled empty p2sh : Bool}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat}

/-- The verifier's larger prefix supplies all linked bytes, executable
permissions and live bytes needed by the stack item test. -/
theorem truthPrefix {m : Memory} (text : TemplateText p m tmp base verdictCode)
    (reserve : Span live base verdictCode.size) :
    Text.Mapped base truthCode m ∧ TextAccess p base truthCode.size ∧
      Span live base truthCode.size := by
  have fits : 0 + 876 ≤ verdictCode.size := by decide +kernel
  have eq : region verdictCode 0 876 = truthCode := by
    simp only [verdictCode, truthCode, region, List.toList_toArray, List.drop_zero,
      List.take_take]
    rfl
  have bytes := region_mapped text.1 0 876
  have fetch := region_span text.2.1.2 fits
  have keep := region_span reserve fits
  rw [eq, BitVec.add_zero] at bytes fetch keep
  exact ⟨bytes, ⟨text.2.1.1, fetch⟩, keep⟩

/-- The verifier's registers, flags, template inputs and live storage
at the second interpreter call. -/
structure Continuation (p : Permissions) (live remaining : Word → Prop)
    (base eval sp low tmp guard canary witness : Word) (r : Nat → Word)
    (enabled empty p2sh : Bool) (s : State) : Prop where
  /-- The release calls preserve the still-live subset. They may reuse
  the retired interpreter and template frames below the verifier. -/
  subset : ∀ a, remaining a → live a
  /-- Both predicates have protected inputs and share the same guard. -/
  tests : TemplateEnv p s.mem base sp tmp guard witness r enabled empty
    (Protected live sp low (r 15))
  /-- The two checks have live inputs through both allocations. -/
  keep : Reserved live base sp low witness r enabled
  /-- Initialization of the program leaves those inputs alone. -/
  clear : ClearSafe base sp witness r enabled
  /-- The interpreter shares the verifier's guard and error output. -/
  env : Environment p s.mem eval sp (r 15) guard canary
  /-- The verifier's caller saves are in place and delete is loaded. -/
  cleanup : Cleanup p remaining base sp guard canary r s.mem
  /-- The numeric helper cannot modify the guard. -/
  key : DisjointRead low 144 guard 8
  /-- The 120-byte shared area stays separate from new allocations. -/
  slots : Span live tmp 120
  /-- The caller copy did not allocate any elements. -/
  copy : EmptyCopy s.mem sp
  /-- The selected witness is in s2. -/
  ptr : s.regs 18 = witness
  /-- The flags contain the specified witness bit. -/
  flag : r 13 &&& 2048 = if enabled then 2048 else 0
  /-- The saved P2SH bit matches the caller's setting. -/
  bit : readLE s.mem (sp + 8) 8 = if p2sh then 1 else 0
  /-- Witness validation requires P2SH. -/
  flags : enabled → p2sh
  /-- The clean stack policy flag is off. -/
  off : r 13 &&& 256 = 0
  /-- Any supplied status remains live. -/
  status : r 15 ≠ 0 → Span remaining (r 15) 4

/-- The saved canary still matches the actual guard after both calls.
The verifier and delete entry remain mapped at the original addresses. -/
theorem Continuation.cleanupAfter
    (h : Continuation p live remaining base eval sp low tmp guard canary witness r
      enabled empty p2sh s)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t)
    (run : Both p live response (eval + 1318) low buf fresh s t)
    (saved : Saved t.mem sp canary r) :
    Cleanup p remaining base sp guard canary r t.mem := by
  have env := h.cleanup
  have safe : Protected live sp low (r 15) guard 8 :=
    ⟨env.key.2.1.mono h.subset, h.key, h.env.value.2.2⟩
  exact ⟨⟨run.mapped env.code.1 env.code.2.1 (env.code.2.2.mono h.subset), env.code.2⟩,
    ⟨run.mapped env.release.1 env.release.2.1 (env.release.2.2.mono h.subset),
      env.release.2⟩,
    env.frame, env.aligned, env.caller, saved,
    env.key.1, env.key.2.1, (positiveRead call done safe).trans env.key.2.2⟩

/-- On a positive interpreter return, the actual allocations and saved
caller state suffice to finish the verifier with the witness rule. -/
theorem Continuation.finish
    (h : Continuation p live remaining base eval sp low tmp guard canary witness r
      enabled empty p2sh s)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (stack : child sp = low + 144)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t)
    (run : Both p live response (eval + 1318) low buf fresh s t)
    (truth : TopChoice base sp guard r s.regs t.mem true u)
    (runtime : ∀ start, CheckedTrace p u start → start.pc = base + 380 →
      Releases p remaining response base sp fresh buf 1 start) :
    ThroughCleanup p remaining response base sp fresh buf 1 u (fun out =>
      ∃ heap, Routed sp tmp t.mem heap ∧ Decided r remaining heap (!(enabled && !empty)) out) := by
  have frame := h.cleanup.frame.2.mono h.subset
  obtain ⟨bit, copy, saved⟩ :=
    positiveFrame h.env call stack frame done h.copy h.cleanup.saved
  have env := h.tests.positive call done run h.keep
  have cleanup := h.cleanupAfter call done run saved
  have item := positiveElement call done
  obtain ⟨_, _, _, _, alloc, _⟩ := done
  have slot := positiveSlot h.subset h.env h.status alloc
  have gap : DisjointRead sp 128 fresh 24 := by
    simpa using (positiveApart alloc frame).storeField 0 128 (by decide)
  have key : DisjointRead sp 128 guard 8 := by
    simpa using h.env.value.2.2.1.storeField 0 128 (by decide)
  have flag := bit.trans h.bit
  rw [← truth.2.1] at env cleanup flag item copy
  exact finishShort env h.clear truth h.ptr h.flag flag h.flags h.off cleanup key item copy
    gap (positiveApart alloc h.slots) slot runtime

end BtcLean.Impl.ISA.RV64.Verify
