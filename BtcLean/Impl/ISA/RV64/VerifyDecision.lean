import BtcLean.Impl.ISA.RV64.VerifyWitness

/-!
  # The RV64 verifier return after deciding a legacy spend

  Once the template checks have determined the branch, the status
  update must preserve the vector header, guard and saved registers.
  The following releases must preserve the status output.

  Checked claims:
  * The status write preserves all the inputs needed for destruction.
  * The linked caller returns the decision and its matching status
    through the exact releases required by the top stack element.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {s : State}
  {base sp guard canary code fresh buf cap : Word} {ok : Bool}
  {live : Word → Prop} {response : State → Option State}

/-- A supplied status word is writable, live until return and separate
from the frame, stack guard and allocated vector. -/
def StatusSlot (p : Permissions) (live : Word → Prop) (sp guard fresh err : Word) : Prop :=
  err ≠ 0 → DataAccess p.writable err 4 ∧ Span live err 4 ∧
    DisjointRead err 4 sp 720 ∧ DisjointRead err 4 guard 8 ∧ DisjointRead err 4 fresh 24

private theorem reportKept {a err : Word} {n : Nat} (safe : err ≠ 0 → DisjointRead err 4 a n) :
    readLE (report m err code) a n = readLE m a n := by
  by_cases absent : err = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (safe absent).read_store]

private theorem reportMapped {a err : Word} {image : Array (BitVec 8)}
    (mapped : Text.Mapped a image m) (ex : TextAccess p a image.size)
    (access : err ≠ 0 → DataAccess p.writable err 4) :
    Text.Mapped a image (report m err code) := by
  by_cases absent : err = 0
  · rwa [report, ite_eq_left absent]
  rw [report, ite_eq_right absent]
  exact fun i hi =>
    ((access absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m code).trans (mapped i hi)

/-- The optional write preserves the code, guard and saved registers
required after deciding the verdict. -/
theorem Cleanup.reported (env : Cleanup p live base sp guard canary r m)
    (slot : StatusSlot p live sp guard fresh (r 15)) :
    Cleanup p live base sp guard canary r (report m (r 15) code) := by
  have access := fun nz => (slot nz).1
  exact ⟨⟨reportMapped env.code.1 env.code.2.1 access, env.code.2⟩,
    ⟨reportMapped env.release.1 env.release.2.1 access, env.release.2⟩,
    env.frame, env.aligned, env.caller,
    env.saved.after (keeps_report m code (fun nz => (slot nz).2.2.1)),
    env.key.1, env.key.2.1, (reportKept (fun nz => (slot nz).2.2.2.1)).trans env.key.2.2⟩

/-- The optional write preserves the one-element stack header. -/
theorem Single.reported (stack : Single m sp fresh)
    (safe : r 15 ≠ 0 → DisjointRead (r 15) 4 sp 720) :
    Single (report m (r 15) code) sp fresh := by
  have kept := keeps_report (lo := 0) m code safe
  unfold Keeps at kept
  simpa (disch := decide) only [Single, kept] using stack

/-- The final status for a true legacy item after both template tests
is either success or an unexpected witness. -/
def finalCode (ok : Bool) : Word := if ok then 0 else 42

/-- The caller receives the Boolean result and the corresponding
optional status. Every other live byte retains its earlier value. -/
def Decided (r : Nat → Word) (live : Word → Prop) (m : Memory) (ok : Bool) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = (if ok then 1 else 0) ∧
  (r 15 ≠ 0 → (readLE t.mem (r 15) 4).truncate 32 = (finalCode ok).truncate 32) ∧
  Tokenizer.Keeps live (report m (r 15) (finalCode ok)) t.mem

/-- The single allocated element is readable and its header records
the original payload address and allocated size. -/
def OneItem (p : Permissions) (m : Memory) (sp fresh buf cap : Word) : Prop :=
  Single m sp fresh ∧ fresh ≠ 0 ∧ Span p.readable fresh 24 ∧ fresh.toNat % 8 = 0 ∧
    readLE m fresh 8 = buf ∧ readLE m (fresh + 16) 8 = buf + cap

/-- The status word changes neither the stack header nor the fields
used to release the element's backing storage. -/
theorem OneItem.reported (one : OneItem p m sp fresh buf cap)
    (slot : StatusSlot p live sp guard fresh (r 15)) :
    OneItem p (report m (r 15) code) sp fresh buf cap := by
  obtain ⟨stack, nz, read, aligned, ptr, capPtr⟩ := one
  have safe := fun h => (slot h).2.2.2.2
  refine ⟨stack.reported (fun h => (slot h).2.2.1), nz, read, aligned, ?_, ?_⟩
  · exact (reportKept (fun h => by simpa using (safe h).field 0 8 (by decide))).trans ptr
  · exact (reportKept (fun h => (safe h).field 16 8 (by decide))).trans capPtr

/-- The path to return has only the two possible sized delete responses.
The final checked step retires the verifier's return instruction. -/
def ThroughCleanup (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp fresh buf cap : Word) (s : State) (post : State → Prop) : Prop :=
  ∃ start mid back, CheckedTrace p s start ∧ start.pc = base + 380 ∧
    Payload p live response base sp fresh buf cap start mid ∧
    ViaDelete p live response base sp 472 fresh 24 mid back ∧ Returns p back post

/-- From the final branch, the supplied verdict and its matching status
survive the releases and the actual return to the original caller. -/
theorem returnDecision (env : Cleanup p live base sp guard canary r m)
    (mapped : Text.Mapped base verdictCode m) (ex : TextAccess p base verdictCode.size)
    (decision : Decision base sp guard r m ok s)
    (copy : EmptyCopy m sp) (null : readLE m (sp + 104) 8 = 0)
    (one : OneItem p m sp fresh buf cap) (slot : StatusSlot p live sp guard fresh (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      Releases p live response base sp fresh buf cap start) :
    ThroughCleanup p live response base sp fresh buf cap s (Decided r live m ok) := by
  obtain ⟨pc, same, args⟩ := decision
  subst m
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨start, path, dest, written, ready⟩ := publish mapped env.frame.1 aligned pc args
    copy null (fun nz => (slot nz).1) (fun nz => (slot nz).2.2.1) ex
  have after : Cleanup p live base sp guard canary r start.mem := by
    rw [written]
    exact env.reported slot
  have item : OneItem p start.mem sp fresh buf cap := by
    rw [written]
    exact one.reported slot
  obtain ⟨stack, nz, read, align, ptr, limit⟩ := item
  obtain ⟨mid, back, payload, release, before, out, trace, ret, step, link, restored, result,
      kept⟩ :=
    finishOne after dest ready.1 ready.2.1 ready.2.2 stack nz read align ptr limit
      (runtime start path dest)
  rw [written] at kept
  refine ⟨start, mid, back, path, dest, payload, release, before, out, trace, ret, step,
    link, restored, result, ?_, kept⟩
  intro present
  rw [kept.read (slot present).2.1, report, ite_eq_right present, readLE_store32]
  rfl

end BtcLean.Impl.ISA.RV64.Verify
