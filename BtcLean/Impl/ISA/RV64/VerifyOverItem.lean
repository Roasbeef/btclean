import BtcLean.Impl.ISA.RV64.VerifyZeroFrame
import BtcLean.Impl.ISA.RV64.EvalSuffixOverLimit

/-!
  # RV64 verifier cleanup after an allocated count failure

  The locking interpreter returns false after leaving one item.
  The verifier bypasses its stack truth test and retains the count
  status while releasing the actual item and any payload.

  Checked claims:
  * The false return reaches the destructor with verdict zero.
  * The sized releases and checked return preserve status six and
    all remaining live reads.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {s t : State} {r regs : Nat → Word}
  {bias base sp fn guard canary fresh buf cap : Word} {live remaining : Word → Prop}
  {response : State → Option State}

/-- A false return from the locking interpreter loads the saved
stack bounds and computes the byte capacity without changing the error. -/
theorem failedItemWith {first last limit : Word}
    (mapped : Text.Mapped base truthCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (no : regs 10 = 0)
    (start : readLE m (sp + 80) 8 = first) (stop : readLE m (sp + 88) 8 = last)
    (cap : readLE m (sp + 96) 8 = limit)
    (ex : TextAccess p base truthCode.size) :
    CheckedArrives p ⟨base + 328, regs, m⟩ (fun t =>
      t.pc = base + 380 ∧ Cursors r sp guard 0 first last (limit - first) t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, _, _, _, _, _, key⟩ := live
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, start, stop, cap]
  iterate 3 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, ⟨⟨top, gp, tp, key, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

/-- A false return from the locking interpreter loads the empty
copy and enters the cleanup path without writing a new error. -/
theorem failedItem (mapped : Text.Mapped base truthCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (no : regs 10 = 0) (copy : EmptyCopy m sp)
    (ex : TextAccess p base truthCode.size) :
    CheckedArrives p ⟨base + 328, regs, m⟩ (fun t =>
      t.pc = base + 380 ∧ Ready r sp guard 0 t.regs ∧ t.mem = m) := by
  obtain ⟨t, path, pc, cur, same⟩ :=
    failedItemWith mapped access aligned live no copy.1 copy.2.1 copy.2.2 ex
  exact ⟨t, path, pc, ⟨cur.1, cur.2.1, cur.2.2.1⟩, same⟩

/-- The recorded return from the locking interpreter preserves the
caller registers needed to enter the destructor with verdict zero. -/
theorem overReady
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Eval.OverItem live s.regs s.mem (child sp) fresh buf (buf + cap) t)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (copy : EmptyCopy t.mem sp) (mapped : Text.Mapped base truthCode t.mem)
    (ex : TextAccess p base truthCode.size) :
    CheckedArrives p t (fun u =>
      u.pc = base + 380 ∧ Ready r sp guard 0 u.regs ∧ u.mem = t.mem) := by
  obtain ⟨_, ret, _, _, _, _, _, _, _, _, args⟩ := call
  obtain ⟨pc, regs, heap⟩ := t
  obtain ⟨addr, restored, no, _⟩ := done
  dsimp only at addr restored no copy mapped
  rw [ret] at addr
  subst pc
  obtain ⟨_, top, gp, tp, s0, s1, _, s3, s4, _, _, s7, s8, _⟩ := restored
  have current : Live r sp guard regs := by
    simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
  exact failedItem mapped access aligned current no copy ex

/-- When the locking interpreter reports the operation count error
with one item, the verifier releases the original allocations and
returns false with the same optional status six. -/
theorem finishOverItem {owned : Word → Prop}
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (alloc : StackMove.Allocation owned p fresh)
    (done : Eval.OverItem live s.regs s.mem (child sp) fresh buf (buf + cap) t)
    (mapped : Text.Mapped base truthCode t.mem) (ex : TextAccess p base truthCode.size)
    (env : Cleanup p remaining base sp guard canary r t.mem)
    (copy : EmptyCopy t.mem sp) (slot : r 15 ≠ 0 → Span remaining (r 15) 4)
    (runtime : ∀ start, CheckedTrace p t start → start.pc = base + 380 →
      Releases p remaining response base sp fresh buf cap start) :
    ThroughCleanup p remaining response base sp fresh buf cap t (fun out =>
      out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = 0 ∧
      (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 6) ∧
      Tokenizer.Keeps remaining t.mem out.mem) := by
  have aligned : sp.toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨start, path, dest, ready, same⟩ := overReady call done env.frame.1 aligned copy mapped ex
  obtain ⟨_, _, dst, _, _, _, _, _, err, _⟩ := call
  obtain ⟨_, _, _, stack, item, status, _⟩ := done
  rw [dst] at stack
  rw [err] at status
  have align := alloc.2.2.1
  obtain ⟨mid, back, payload, release, before, out, trace, ret, step, link, restored, result,
      kept⟩ :=
    finishOne (s := start) (verdict := 0) (by rw [same]; exact env) dest ready.1 ready.2.1
      ready.2.2 (by rw [same]; exact singleHeader stack) alloc.1.1 alloc.1.2.1 (by omega)
      (by rw [same]; exact item.1) (by rw [same]; exact item.2.2) (runtime start path dest)
  rw [same] at kept
  refine ⟨start, mid, back, path, dest, payload, release, before, out, trace, ret, step,
    link, restored, result, ?_, kept⟩
  intro nz
  rw [kept.read (slot nz)]
  exact status nz

end BtcLean.Impl.ISA.RV64.Verify
