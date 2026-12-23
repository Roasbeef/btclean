import BtcLean.Impl.ISA.X86.VerifySuffixPayloads

/-!
  # Releasing the stack after a failed unlocking call

  At the failure branch the verifier loads the two occupied ends
  of its vector, skips the locking script and enters the ordinary
  loop that releases each payload and the entire array.

  Checked claims:
  * The linked instructions reach the destructor with result false.
  * The destructor returns to the original caller with status 15.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Full

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open RV64 (Permissions)
open VectorFrame (zeroAdd)
open SpendImages EvalImages

set_option maxRecDepth 65536

section

variable {p : Permissions} {m : Memory} {f : Flags} {regs : Nat → Word}
  {base sp fs first last : Word}

/-- The verifier branches on the failed unlocking call, loading the stack
bounds and clearing the saved verdict before entering the destructor. -/
theorem enterDestructor (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632)
    (top : regs 4 = sp + 1856) (bp : regs 5 = sp + 2624) (no : regs 0 = 0)
    (start : readLE m (sp + 1984#64) 8 = first)
    (stop : readLE m (sp + 1992#64) 8 = last)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 324, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 750 ∧ t.fsBase = fs ∧ Leaving sp first last false t.regs ∧ t.mem = m) := by
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [no, ite_eq_left (by decide)]
  x86_block mapped 750
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [stop, start]
  exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, ⟨rfl, bp, rfl, rfl, rfl⟩, rfl⟩

end

open VerifyWitness (sp low)
open Eval.Payload.Sequence (Mark)
open KeyHash (flagRegisters)

variable {flags : Script.Flags} {sig : List UInt8} {s t pre call back : State} {h : Mark}
  {m : Memory} {array : Word} {capacity : Nat}

/-- The final release resumes at the guarded exit. Its checked RET
preserves all the live reads outside the verifier's spills. -/
theorem LastArray.finish (h : LastArray flags array capacity pre call back) :
    Returns permissions back (fun out => out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧
      GetOp.Restored (flagRegisters flags) out.regs ∧ out.regs 0 = 0 ∧
      Retained live sp pre.mem out.mem) := by
  obtain ⟨loc, _, tls⟩ := h.request.resume h.abi
  obtain ⟨env, kept⟩ := h.env.after h.request h.abi.2.2.2.2
  have bp := (h.abi.2.2.2.1 5 (by decide)).trans h.bp
  have verdict := (h.abi.2.2.2.1 12 (by decide)).trans h.verdict
  have run := retire (f := back.flags) env.code.1 env.access env.key.1 env.key.2.2.2
    env.stack env.link env.saved bp env.code.2.1
  have entry : (⟨coreAMD64VerifyScriptBase + 836, back.regs, back.flags, back.mem, pre.fsBase⟩ :
      State) = back := by rw [← loc, ← tls]
  rw [entry, verdict] at run
  obtain ⟨before, out, trace, dec, step, pc, thread, restored, val, same⟩ := run
  exact ⟨before, out, trace, dec, step, pc, thread.trans h.tls, restored, val, same.symm ▸ kept⟩

/-- The verifier branches from the interpreter's RET to the occupied
stack, releases each payload and all allocated slots, then executes
the RET at its own guarded exit. -/
def SuffixPath (flags : Script.Flags) (m : Memory) (sig : List UInt8) (out : State) : Prop :=
  ∃ s h t u pre call back,
    FailedPrefix flags m sig s h t ∧
    CheckedTrace permissions t u ∧ u.pc = coreAMD64VerifyScriptBase + 750 ∧
    Payloads h.array h.count h.items u pre ∧ LastArray flags h.array h.count pre call back ∧
    Returns permissions back (· = out) ∧
    Decided (flagRegisters flags) live t.mem sp 0x6000 0x5000 15 false out

/-- The checked suffix path includes the ordinary complete stack
destructor and the same final return. -/
theorem SuffixPath.checked {out : State} (run : SuffixPath flags m sig out) :
    ∃ s h t, FailedPrefix flags m sig s h t ∧
    ThroughStack permissions live respond coreAMD64VerifyScriptBase sp h.array h.count
      h.items t (· = out) ∧
    Decided (flagRegisters flags) live t.mem sp 0x6000 0x5000 15 false out := by
  obtain ⟨s, h, t, u, _, _, back, start, path, pc, drops, last, ret, done⟩ := run
  exact ⟨s, h, t, start, ⟨u, back, path, pc, drops.checked last, ret⟩, done⟩

/-- The interpreter's occupied stack is released by the linked verifier.
Its final RET restores the caller and retains the reported script error. -/
theorem FailedPrefix.release (run : FailedPrefix flags m sig s h t)
    (ctx : Context permissions m 0 sp 0x6000 (flagRegisters flags 9) 0xc0ffee)
    (link : Link permissions m sp (flagRegisters flags 9) 0x5000)
    (res : Zero permissions live live m 0 sp low 0x6000 0xc0ffee
      (flagRegisters flags)) :
    ∃ out, SuffixPath flags m sig out := by
  have reached := run
  obtain ⟨env, main, again⟩ := run.cleanup ctx link res
  obtain ⟨_, _, _, _, start, _, _, _, _, _, done⟩ := run
  obtain ⟨_, _, top, bp, _⟩ := start.1
  obtain ⟨rsp, _, rbp, _⟩ := done.restored
  rw [top, BitVec.add_assoc] at rsp
  have stop := main.header.2.1
  rw [BitVec.add_assoc] at stop
  have arrived := enterDestructor (f := t.flags) (fs := 0x6000) env.code.1 env.access
    rsp (rbp.trans bp) done.no main.header.1 stop env.code.2.1
  have here : (⟨coreAMD64VerifyScriptBase + 324, t.regs, t.flags, t.mem, 0x6000⟩ : State) = t := by
    rw [← done.pc, ← done.tls]
  rw [here] at arrived
  obtain ⟨_, u, path, addr, thread, leave, same⟩ := arrived
  have route : Routed t.mem u.mem sp (flagRegisters flags 9) 15 := by
    refine ⟨t.mem, fun _ _ _ => rfl, rfl, ?_⟩
    rw [again, same]
    exact fun _ _ _ => rfl
  have active : Cleanup permissions live coreAMD64VerifyScriptBase sp u.fsBase
      0xc0ffee 0x5000 (flagRegisters flags) u.mem := by rw [same, thread]; exact env
  obtain ⟨pre, call, back, drops, last, kept⟩ :=
    releasePayloads active thread addr leave (same.symm ▸ main)
  obtain ⟨before, out, trace, dec, step, pc, tls, restored, val, intact⟩ := last.finish
  have preserved : Retained live sp u.mem out.mem :=
    fun a n area gap => (intact a n area gap).trans (kept a n area gap)
  refine ⟨out, s, h, t, u, pre, call, back, reached, path, addr, drops, last,
    ⟨before, out, trace, dec, step, rfl⟩, pc, tls, restored, val, ?_, ?_⟩
  · intro nz
    rw [preserved _ _ (res.status nz) ((ctx.status nz).2.flip.storeField 1864 104 (by decide))]
    exact route.status ctx.status nz
  intro a j area outside
  exact (preserved a j area (outside.1.storeField 1864 104 (by decide))).trans
    (route.preserved a j outside)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Full
