import BtcLean.Impl.ISA.RV64.VerifyDecision
import BtcLean.Impl.ISA.RV64.VerifyTruth
import BtcLean.Impl.ISA.RV64.EvalCopyReturn

/-!
  # The RV64 verifier rejects one false stack item

  The interpreter can return true and leave one empty item. The verifier
  then takes the same error branch as for an absent item. The allocated
  stack still needs its sized release.

  Checked claims:
  * The linked stack test recognizes the copied empty byte vector as false.
  * A false item selects verdict zero and optional error two.
  * An empty element has no payload to release.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard canary fresh : Word} {s t : State}
  {live : Word → Prop} {response : State → Option State}

/-- A successful second interpreter return with the copied empty byte
vector takes the false branch of the verifier's actual stack test. -/
theorem testZero (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Eval.Copy.Success p live s.regs s.mem (child sp) fresh t)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (mapped : Text.Mapped base truthCode t.mem) (ex : TextAccess p base truthCode.size) :
    CheckedArrives p t (TopChoice base sp guard r s.regs t.mem false) := by
  obtain ⟨pc, regs, heap⟩ := t
  obtain ⟨_, link, dst, _, _, _, _, _, _, _, args⟩ := call
  obtain ⟨ret, restored, ok, element, header, holds, _⟩ := done
  dsimp only at ret restored ok header holds
  rw [link] at ret
  subst pc
  rw [dst] at header
  obtain ⟨_, top, gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  have kept : Live r sp guard regs := by
    simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
  have words := element.2.2.1
  have input : ScriptRange heap 0 0 [] :=
    ⟨rfl, by decide, fun i hi => by simp at hi⟩
  obtain ⟨u, path, site, same, intact, yes, witness, stack⟩ :=
    singleItem mapped access aligned kept ok header element.1.2.1 (by omega)
      holds.1.1 holds.1.2.1 input ⟨by decide, fun i hi => by simp at hi⟩ ex
  exact ⟨u, path, site, same, intact, yes, witness.trans s2, stack.trans s10⟩

/-- A false item selects verdict zero and error two. The destructor
receives the saved stack bounds and the allocation size. -/
theorem rejectItemWith {first last limit : Word}
    (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs)
    (start : readLE m (sp + 80) 8 = first) (finish : readLE m (sp + 88) 8 = last)
    (cap : readLE m (sp + 96) 8 = limit)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 362, regs, m⟩ (fun t =>
      t.pc = base + 380 ∧ Cursors r sp guard 0 first last (limit - first) t.regs ∧
      t.mem = report m (r 15) 2) := by
  obtain ⟨top, gp, tp, err, _, _, _, _, canary⟩ := live
  rv_block mapped
  rw [top, start, finish, cap, err]
  iterate 3 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 15 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    rv_block mapped 380
    exact ⟨_, .refl, rfl, ⟨⟨top, gp, tp, canary, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
  rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
  rv_block mapped
  rw [err]
  refine ⟨status absent, ?_⟩
  have changed : Text.Mapped base part (storeLE 4 m (r 15) 2) :=
    fun i hi => ((status absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 2).trans
      (mapped i hi)
  rv_block changed 380
  exact ⟨_, .refl, rfl, ⟨⟨top, gp, tp, canary, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

/-- The false stack item and empty stack copy lead to the eval-false
error and verdict zero at the destructor entry. -/
theorem rejectItem (mapped : Text.Mapped base part m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (copy : EmptyCopy m sp)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 362, regs, m⟩ (fun t =>
      t.pc = base + 380 ∧ Ready r sp guard 0 t.regs ∧ t.mem = report m (r 15) 2) := by
  obtain ⟨t, path, pc, cur, mem⟩ := rejectItemWith mapped access aligned live
    copy.1 copy.2.1 copy.2.2 status ex
  exact ⟨t, path, pc, ⟨cur.1, cur.2.1, cur.2.2.1⟩, mem⟩

/-- A false top item selects error two and verdict zero. The verifier
also releases any non-null backing buffer before releasing the element. -/
theorem returnFalseItem {buf cap : Word} {args : Nat → Word}
    (env : Cleanup p live base sp guard canary r m)
    (choice : TopChoice base sp guard r args m false s)
    (copy : EmptyCopy m sp) (item : OneItem p m sp fresh buf cap)
    (slot : StatusSlot p live sp guard fresh (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      Releases p live response base sp fresh buf cap start) :
    ThroughCleanup p live response base sp fresh buf cap s (fun out =>
      out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = 0 ∧
      (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 2) ∧
      Tokenizer.Keeps live (report m (r 15) 2) out.mem) := by
  obtain ⟨addr, rs, heap⟩ := s
  obtain ⟨pc, same, args, _⟩ := choice
  dsimp only at pc same args
  subst addr heap
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨start, path, dest, ready, written⟩ :=
    rejectItem env.code.1 env.frame.1 aligned args copy (fun nz => (slot nz).1) env.code.2.1
  have after : Cleanup p live base sp guard canary r start.mem := by
    rw [written]
    exact env.reported slot
  have one : OneItem p start.mem sp fresh buf cap := by
    rw [written]
    exact item.reported slot
  obtain ⟨stack, nz, read, align, ptr, limit⟩ := one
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

/-- The caller sees the eval-false code and verdict zero. The only
external response releases the 24-byte stack allocation. -/
theorem returnFalse {args : Nat → Word} (env : Cleanup p live base sp guard canary r m)
    (choice : TopChoice base sp guard r args m false s)
    (copy : EmptyCopy m sp) (item : OneItem p m sp fresh 0 0)
    (slot : StatusSlot p live sp guard fresh (r 15))
    (runtime : ∀ start, CheckedTrace p s start → start.pc = base + 380 →
      Releases p live response base sp fresh 0 0 start) :
    ∃ mid back, CheckedTrace p s mid ∧ ViaDelete p live response base sp 472 fresh 24 mid back ∧
      Returns p back (fun out => out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = 0 ∧
        (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 2) ∧
        Tokenizer.Keeps live (report m (r 15) 2) out.mem) := by
  obtain ⟨start, mid, back, path, _, payload, release, done⟩ :=
    returnFalseItem env choice copy item slot runtime
  rw [Payload, ite_eq_left rfl] at payload
  exact ⟨mid, back, path.trans payload, release, done⟩

end BtcLean.Impl.ISA.RV64.Verify
