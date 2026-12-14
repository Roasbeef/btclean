import BtcLean.Impl.ISA.RV64.EvalCopyReady

/-!
  # The RV64 interpreter frame across an empty push

  The copy helper operates below the private frame. The saved registers,
  guard, advanced cursor and empty work vectors must survive the allocation
  and the insertion. The size test reloads the same reciprocal.

  Checked claims:
  * The reached operator new request is for one element of 24 bytes.
  * The linked return restores the interpreter's loop state and leaves
    the stack pointing to that element.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out saved : Memory}
  {r regs : Nat → Word} {base sp guard canary data stop fresh : Word}
  {s t : State} {response : State → Option State}

/-- The request records the actual call to operator new, including its
link back to the helper and the allocated pointer. -/
def ViaCopy (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp fresh : Word) (s t : State) : Prop :=
  ViaNew p live response (base + -0x4b752 + 0x25ae10) (base + -0x4b752 + 446)
    (sp + -112) 24 fresh s t

/-- The active frame and caller storage outside the helper's spills and
the main stack header keep their original values. -/
def Kept (live : Word → Prop) (sp stack : Word) (m out : Memory) : Prop :=
  ∀ a k, Span live a k → DisjointRead (sp + -112) 112 a k → DisjointRead stack 24 a k →
    readLE out a k = readLE m a k

/-- The copy helper preserves every word of the caller's reserved frame. -/
theorem slot {stack err : Word} (keep : Kept live sp stack heap out)
    (reserved : Numeric.LiveExit live base sp stack err) (off : Word)
    (hi : off.toNat + 8 ≤ 1744) :
    readLE out (sp + off) 8 = readLE heap (sp + off) 8 :=
  keep _ _ (by simpa using reserved.frame.field off.toNat 8 hi)
    (by simpa using (belowReader sp).field off.toNat 8 hi)
    (by simpa using reserved.away.field off.toNat 8 hi)

private theorem transfer (env : Inputs p live m r base sp guard canary)
    (frame : ExitFrame p saved heap base sp guard canary r)
    (image : Text.Mapped base coreRV64EvalScript out)
    (keep : Kept live sp (r 10) heap out) :
    ExitFrame p saved out base sp guard canary r := by
  have same := slot keep env.reserved
  have cell := env.copy.cell.2.2
  simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at cell
  obtain ⟨read, ptr, gap, sep, valid, word, outside, away⟩ := frame.check
  have key := env.copy.key
  refine ⟨image, frame.exec, frame.access, frame.aligned, frame.stack, frame.link,
    ⟨read, (keep _ _ env.cell cell env.reserved.cell).trans ptr, gap, sep, valid,
      (keep _ _ key.1 key.2.2.2.1 key.2.2.2.2).trans word, outside, away⟩,
    frame.saved, ?_, frame.out, ?_, ?_, ?_⟩
  · intro off lo hi
    exact (same off hi).trans (frame.kept off lo hi)
  · exact (same _ (by decide)).trans frame.alt
  · exact (same _ (by decide)).trans frame.last
  · exact (same _ (by decide)).trans frame.empty

/-- The stack limit check can still read the original reciprocal after insertion. -/
theorem inverse (env : Inputs p live m r base sp guard canary)
    (input : StackCopy.Inputs p live heap regs (base + -0x4b752) (sp + -112) guard canary)
    (keep : Kept live sp (r 10) heap out) :
    Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree out ∧
    DataAccess p.readable (base + 0x2ab478#64) 8 := by
  obtain ⟨mapped, read, safe⟩ := input.inv
  simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at mapped read safe
  refine ⟨?_, read⟩
  intro i hi
  have fits : i + 1 ≤ coreRV64InverseThree.size := by omega
  have apart : DisjointRead (r 10) 24 (base + 0x2ab478#64) coreRV64InverseThree.size :=
    env.reserved.factor
  have eq := keep _ _ (env.factor.field i 1 fits) (safe.field i 1 fits) (apart.field i 1 fits)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (mapped i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- With any remaining suffix the linked copy helper returns to the
size check with an allocated empty item, the caller's registers and
the exit frame intact. -/
theorem copied {cursor : Word} (env : Inputs p live m r base sp guard canary)
    (path : CheckedTrace p ⟨base, r, m⟩ s)
    (state : ReadyAt p live m r base sp guard canary cursor s)
    (runtime : StackCopy.Runtime p live response (base + -0x4b752) (sp + -112) ⟨base, r, m⟩) :
    ∃ t fresh, ViaCopy p live response base sp fresh ⟨base, r, m⟩ t ∧
      StackMove.Allocation live p fresh ∧ Output.Header t.mem fresh 0 0 0 ∧
      Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Kept live sp (r 10) s.mem t.mem ∧
      t.pc = base + 1376 ∧ GetOp.Restored s.regs t.regs ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r := by
  obtain ⟨pc, rs, mem⟩ := s
  obtain ⟨dest, link, top, gp, tp, stack, dst, err, last, depth, src, empty, args, _,
    saved, exit⟩ := state
  dsimp only at dest link top gp tp stack dst err last depth src empty args exit
  subst pc
  have rt : StackCopy.Runtime p live response (base + -0x4b752) (sp + -112)
      ⟨base + -0x4b752, rs, mem⟩ :=
    fun call trace => runtime call (path.trans trace)
  obtain ⟨call, back, trace, pc, code, exec, low, ret, size, reply, resume, before, t,
      after, _, step, addr, restored, fresh, item, header, same⟩ :=
    StackCopy.returns_first args (dst.symm ▸ empty) src rt
  have via : ViaNew p live response (base + -0x4b752 + 0x25ae10)
      (base + -0x4b752 + 446) (sp + -112) 24 (back.regs 10)
      ⟨base + -0x4b752, rs, mem⟩ t :=
    ⟨call, back, trace, pc, code, exec, low, ret, size, reply, resume, rfl, after.tail step⟩
  rw [dst] at header same
  have keep : Kept live sp (r 10) mem t.mem := same
  have frame := transfer env exit (via.mapped exit.image exit.exec env.reserved.image) keep
  exact ⟨t, back.regs 10, via.prepend path, fresh, item, header, keep, addr.trans link,
    restored, saved, frame⟩

/-- The copy and its allocation leave one empty stack element. The
interpreter can finish the last iteration and return success. -/
theorem insert (env : Inputs p live m r base sp guard canary)
    (path : CheckedTrace p ⟨base, r, m⟩ s)
    (state : Ready p live m r base sp guard canary s)
    (runtime : StackCopy.Runtime p live response (base + -0x4b752) (sp + -112) ⟨base, r, m⟩) :
    ∃ t fresh, ViaCopy p live response base sp fresh ⟨base, r, m⟩ t ∧
      StackMove.Allocation live p fresh ∧ Output.Header t.mem fresh 0 0 0 ∧
      Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Kept live sp (r 10) s.mem t.mem ∧
      Returns p t (fun u =>
        u.pc = r 1 ∧ GetOp.Restored r u.regs ∧ u.regs 10 = 1 ∧
        u.mem = clearError (r 16) t.mem) := by
  obtain ⟨t, ptr, via, fresh, item, header, keep, addr, restored, _, frame⟩ :=
    copied env path state runtime
  obtain ⟨_, _, top, gp, tp, stack, _, err, last, depth, _, _, args, _⟩ := state
  obtain ⟨inv, read⟩ := inverse env args keep
  have word := slot keep env.reserved
  obtain ⟨_, sp', gp', tp', _, stk, _, err', _, _, _, _, _, _, _, endReg⟩ := restored
  have endPtr := ((word 208 (by decide)).trans last).trans endReg.symm
  have balanced := (word 96 (by decide)).trans depth
  have cur := stk.trans stack
  have head : Output.Header t.mem (t.regs 9) ptr (ptr + 24)
      (ptr + 24) := cur.symm ▸ header
  refine ⟨t, ptr, via, fresh, item, header, keep, ?_⟩
  have continuation : t = ⟨base + 1376, t.regs, t.mem⟩ := by
    rw [← addr]
  conv => arg 2; rw [continuation]
  exact returns_copy (n := 1) frame (sp'.trans top) (gp'.trans gp) (tp'.trans tp)
    (err'.trans err) (by rw [cur]; exact env.copy.stackVec.2.1)
    (by rw [cur]; exact env.copy.stackVec.2.2.2.1) inv read head.1 head.2.1
    (by decide) endPtr balanced

end BtcLean.Impl.ISA.RV64.Eval.Copy
