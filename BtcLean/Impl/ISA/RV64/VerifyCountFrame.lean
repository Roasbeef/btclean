import BtcLean.Impl.ISA.RV64.EvalOverCount
import BtcLean.Impl.ISA.RV64.VerifyLocking

/-!
  # The verifier frame across an interpreter status report

  A failing EvalScript call writes the same execution data as a
  successful call and reports a different four-byte status. Both
  stores miss the caller's headers and save area.

  Checked claims:
  * The reader frame lies below the verifier frame.
  * Both calls receive a readable, aligned stack header at any depth.
  * Calls that report a status without allocating storage preserve
    the verifier's stacks and saved registers, including the guard.
  * Reads outside the three frames and status slot are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m out heap : Memory}
  {base eval sp guard canary err : Word} {s t : State}

/-- The reader's 112-byte frame is disjoint from the outer verifier. -/
theorem readerApart (sp : Word) : DisjointRead (child sp + -112) 112 sp 720 := by
  intro i hi
  rw [child, BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm sp,
    BitVec.add_sub_cancel, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change 112 ≤ (2 ^ 64 - (2 ^ 64 - 1856) + i % 2 ^ 64) % 2 ^ 64
  omega

/-- The main stack header admits aligned reads outside the reader,
interpreter and output fields for every initial stack depth. -/
theorem mainStackAccess (frames : Frames p sp)
    (env : Environment p m eval sp (r 15) guard canary)
    (dst : regs 10 = sp + 56) (fields : Fields sp (r 15) regs) :
    Span p.readable (regs 10) 24 ∧ (regs 10).toNat % 8 = 0 ∧
    Eval.Numeric.SeparateData regs (child sp) (regs 10) 24 ∧
    DisjointRead (child sp + -112) 112 (regs 10) 24 := by
  rw [dst]
  refine ⟨frames.1.field 56 24 (by decide), ?_,
    ⟨(child_apart sp).field 56 24 (by decide), ?_⟩, (readerApart sp).field 56 24 (by decide)⟩
  · rw [BitVec.toNat_add]
    have := frames.2.2.1
    change (sp.toNat + 56) % 2 ^ 64 % 8 = 0
    omega
  · unfold Eval.Outside
    obtain ⟨record, status⟩ := fields
    rcases record with data | data <;> rw [data, status, BitVec.add_assoc, BitVec.add_assoc]
    all_goals
      exact ⟨DisjointRead.atOffsets _ (by decide), DisjointRead.atOffsets _ (by decide),
        fun nz => (env.status nz).2.1.field 56 24 (by decide)⟩

/-- The interpreter's main stack header has two equal bounds, admits
aligned reads and lies outside the reader, interpreter and output fields. -/
theorem emptyMainStack (frames : Frames p sp)
    (env : Environment p m eval sp (r 15) guard canary)
    (dst : regs 10 = sp + 56) (fields : Fields sp (r 15) regs) (headers : Stacks sp heap) :
    Span p.readable (regs 10) 24 ∧ (regs 10).toNat % 8 = 0 ∧
    Eval.Numeric.SeparateData regs (child sp) (regs 10) 24 ∧
    DisjointRead (child sp + -112) 112 (regs 10) 24 ∧
    readLE heap (regs 10 + 8) 8 = readLE heap (regs 10) 8 := by
  obtain ⟨read, aligned, separate, lower⟩ := mainStackAccess frames env dst fields
  refine ⟨read, aligned, separate, lower, ?_⟩
  rw [dst, BitVec.add_assoc]
  exact headers.2.1.trans headers.1.symm

private theorem reportedWord {statusCode : Word} (env : Environment p m eval sp err guard canary)
    (fields : Fields sp err regs)
    (frame : Eval.AfterRead regs m heap (child sp))
    (status : out = report heap (regs 16) statusCode)
    (k : Word) (fits : k.toNat + 8 ≤ 720) (gap : k.toNat + 8 ≤ 104 ∨ 600 ≤ k.toNat) :
    readLE out (sp + k) 8 = readLE m (sp + k) 8 := by
  have safe : regs 16 ≠ 0 → DisjointRead (regs 16) 4 (sp + k) 8 := by
    rw [fields.2]
    intro nz
    simpa using (env.status nz).2.1.field k.toNat 8 fits
  have low := (readerApart sp).field k.toNat 8 fits
  have high := (child_apart sp).field k.toNat 8 fits
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at low high
  rw [status, Eval.statusRead safe, frame _ _ low high]
  have original := env.resultWord fields k fits gap
  change readLE (report (Eval.pending regs m) (regs 16) 0) (sp + k) 8 = _ at original
  rwa [Eval.statusRead safe] at original

/-- An interpreter that only writes its local fields, status and
private frames preserves the caller's flag, both vector headers,
saved registers and all disjoint reads. -/
theorem readerWrites {code : Word} (env : Environment p m eval sp (r 15) guard canary)
    (fields : Fields sp (r 15) regs) (saved : Saved m sp canary r)
    (frame : Eval.AfterRead regs m heap (child sp))
    (status : out = report heap (regs 16) code) :
    readLE out (sp + 8) 8 = readLE m (sp + 8) 8 ∧
    Keeps sp 56 104 m out ∧ Saved out sp canary r ∧
    ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
      readLE out a n = readLE m a n := by
  have same := reportedWord env fields frame status
  refine ⟨same 8 (by decide) (.inl (by decide)), ?_, saved.after ?_, ?_⟩
  · exact fun k _ hi => same k (by omega) (.inl hi)
  · exact fun k lo hi => same k hi (.inr lo)
  · intro a n safe lower
    have clear := fields.outside safe
    rw [status, Eval.statusRead clear.2.2, frame _ _ lower safe.2.1,
      Eval.pending_read _ clear]

/-- If an interpreter call returns without allocating work storage,
the three stack frames and the optional status slot account for
all observable writes. The verifier's stacks and save area survive. -/
theorem readerFrameAt {code : Word} (env : Environment p m eval sp (r 15) guard canary)
    (fields : Fields sp (r 15) s.regs) (intact : Intact r sp canary m s.mem)
    (frame : Eval.AfterRead s.regs s.mem heap (child sp))
    (status : out = report heap (s.regs 16) code) :
    Stacks sp out ∧ Saved out sp canary r ∧
    ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
      readLE out a n = readLE m a n := by
  obtain ⟨prior, headers, saved⟩ := intact
  obtain ⟨_, words, stable, keep⟩ := readerWrites (env.after prior) fields saved frame status
  exact ⟨headers.after words, stable, fun a n safe lower =>
    (keep a n safe lower).trans (prior a n safe)⟩

/-- When either interpreter call fails before allocating the main
stack, the status, local execution fields and reader frame leave the
outer stack headers, register saves and caller reads intact. -/
theorem failureFrameAt {code : Word} (env : Environment p m eval sp (r 15) guard canary)
    (fields : Fields sp (r 15) s.regs) (intact : Intact r sp canary m s.mem)
    (failed : Eval.Failed code s.regs s.mem (child sp) t) :
    Stacks sp t.mem ∧ Saved t.mem sp canary r ∧
    ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
      readLE t.mem a n = readLE m a n := by
  obtain ⟨_, _, _, heap, frame, status⟩ := failed
  exact readerFrameAt env fields intact frame status

/-- A failed second interpreter call preserves its caller's two stack
headers, saved registers and reads outside the three frames and status. -/
theorem failureFrame {code : Word} (env : Environment p m eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (intact : Intact r sp canary m s.mem)
    (failed : Eval.Failed code s.regs s.mem (child sp) t) :
    Stacks sp t.mem ∧ Saved t.mem sp canary r ∧
    ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
      readLE t.mem a n = readLE m a n := by
  obtain ⟨_, _, _, _, _, _, _, data, err, _⟩ := call
  exact failureFrameAt env ⟨.inr data, err⟩ intact failed

/-- An operation-count error leaves the verifier's headers, saved
registers and external memory intact apart from the status store. -/
theorem countFrame (env : Environment p m eval sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (intact : Intact r sp canary m s.mem)
    (failed : Eval.OverCount s.regs s.mem (child sp) t) :
    Stacks sp t.mem ∧ Saved t.mem sp canary r ∧
    ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
      readLE t.mem a n = readLE m a n :=
  failureFrame (code := 6) env call intact failed

end BtcLean.Impl.ISA.RV64.Verify
