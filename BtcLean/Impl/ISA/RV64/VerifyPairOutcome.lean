import BtcLean.Impl.ISA.RV64.VerifyPairDecision

/-!
  # RV64 verdict branches after the second push

  When the second item is false, the linked code writes EVAL_FALSE
  and skips the template checks. Otherwise the witness rule can turn
  a true item into an unexpected-witness error.

  Checked claims:
  * A false item gives zero and status two before any witness test.
  * Otherwise the verifier returns the witness decision with status
    zero or 42. All three owned allocations are released on either path.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf cap fresh link ptr size array addr last limit : Word}
  {live keep : Word → Prop} {response : State → Option State} {s t u v : State}
  {n k : Nat}

variable {low witness : Word} {enabled empty p2sh ok : Bool}

/-- A false second item selects status two. The verifier frees both
payloads and the array and returns zero with the guard checked. -/
theorem returnFalsePair (env : Cleanup p live base sp guard canary r m)
    (choice : TopChoice base sp guard r regs m false s)
    (copy : EmptyCopy m sp) (items : TwoItems p live m sp array ptr addr n k)
    (slot : StatusSlot p live sp guard array (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      PairReleases p live response base sp array ptr addr n k start) :
    ThroughPair p live response base sp array ptr addr n k s (fun out =>
      out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = 0 ∧
      (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 2) ∧
      Tokenizer.Keeps live (report m (r 15) 2) out.mem) := by
  obtain ⟨loc, rs, heap⟩ := s
  obtain ⟨pc, same, args, _⟩ := choice
  dsimp only at pc same args
  subst loc heap
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨start, path, dest, ready, written⟩ :=
    rejectItem env.code.1 env.frame.1 aligned args copy (fun nz => (slot nz).1) env.code.2.1
  exact returnReportedPair env items slot path dest ready written (runtime start path dest)

/-- After the witness test, the linked code reports the selected
status and returns the corresponding verdict through cleanup. -/
theorem returnPairDecision (env : Cleanup p live base sp guard canary r m)
    (mapped : Text.Mapped base verdictCode m) (ex : TextAccess p base verdictCode.size)
    (decision : Decision base sp guard r m ok s)
    (copy : EmptyCopy m sp) (null : readLE m (sp + 104) 8 = 0)
    (items : TwoItems p live m sp array ptr addr n k)
    (slot : StatusSlot p live sp guard array (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      PairReleases p live response base sp array ptr addr n k start) :
    ThroughPair p live response base sp array ptr addr n k s (Decided r live m ok) := by
  obtain ⟨pc, same, args⟩ := decision
  subst m
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨start, path, dest, written, ready⟩ := publish mapped env.frame.1 aligned pc args
    copy null (fun nz => (slot nz).1) (fun nz => (slot nz).2.2.1) ex
  exact returnReportedPair env items slot path dest ready written (runtime start path dest)

/-- On a true second item, an unexpected witness is the only remaining
reason for rejection on the nonmatching template path. -/
theorem finishPairShort (env : TemplateEnv p s.mem base sp low guard witness r enabled empty)
    (safe : ClearSafe base sp witness r enabled)
    (truth : TopChoice base sp guard r regs m true s) (source : regs 18 = witness)
    (flag : r 13 &&& 2048 = if enabled then 2048 else 0)
    (bit : readLE s.mem (sp + 8) 8 = if p2sh then 1 else 0)
    (flags : enabled → p2sh) (off : r 13 &&& 256 = 0)
    (cleanup : Cleanup p live base sp guard canary r s.mem)
    (key : DisjointRead sp 128 guard 8)
    (items : TwoItems p live s.mem sp array ptr addr n k) (copy : EmptyCopy s.mem sp)
    (item : DisjointRead sp 128 array 48) (apart : DisjointRead low 120 array 48)
    (slot : StatusSlot p live sp guard array (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      PairReleases p live response base sp array ptr addr n k start) :
    ThroughPair p live response base sp array ptr addr n k s (fun out =>
      ∃ heap, Routed sp low m heap ∧ Decided r live heap (!(enabled && !empty)) out) := by
  have eq := truth.2.1
  subst m
  obtain ⟨t, path, frame, decision⟩ := routeShort env safe truth source flag bit flags off
  have next := cleanup.routed path frame key env.key.2
  have pair := items.routed frame item apart
  have text := env.code.executed path
  obtain ⟨start, back, run, dest, releases, before, out, tail, ret, step, result⟩ :=
    returnPairDecision next text.1 text.2.1 decision (copy.routed frame) frame.2.2.2 pair slot
      (fun entry prefixRun => runtime entry (path.trans prefixRun))
  exact ⟨start, back, path.trans run, dest, releases, before, out, tail, ret, step,
    t.mem, frame, result⟩

end BtcLean.Impl.ISA.RV64.Verify
