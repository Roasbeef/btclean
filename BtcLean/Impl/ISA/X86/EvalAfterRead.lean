import BtcLean.Impl.ISA.X86.EvalPushReturn

/-!
  # x86-64 interpreter dispatch after a successful token read

  On the base-version path, opcodes through OP_16 skip the operation
  count update. The first false conditional is absent, so the active
  branch dispatches on the opcode.

  Checked claims:
  * Push opcodes reach the minimal-data flag test.
  * OP_1NEGATE through OP_16 reach the table lookup.
  * Neither route changes memory or the caller's frame registers.
  * A final OP_1 through OP_16 reaches the checked interpreter return.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory}
  {base fs sp : Word} {n : Nat}

private theorem small (bound : n ≤ 96) :
    let x := BitVec.ofNat 64 n
    (x.truncate 32).zeroExtend 64 = x ∧
      (x.truncate 32).toInt ≤ ((96 : Word).truncate 32).toInt ∧
      ¬ (x.truncate 32).toInt < 0 ∧
      (((78 : Word).truncate 32).toInt < (x.truncate 32).toInt ↔ 78 < n) := by
  interval_cases n <;> decide

set_option maxHeartbeats 1400000 in
-- Follow the linked size, version, opcode and conditional tests.
/-- A successful read within the element limit in an active base script
reaches the dispatch table or push path, with the opcode in ESI. -/
theorem afterRead (mapped : Mapped base body m) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520)
    (op : readLE m (sp + 180#64) 4 = BitVec.ofNat 64 n) (bound : n ≤ 96)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 533, r, f, m, fs⟩ (fun t =>
      t.pc = (if 78 < n then base + 1094 else base + 1721) ∧
      t.regs 6 = BitVec.ofNat 64 n ∧ t.fsBase = fs ∧ t.mem = m ∧
      ∀ j, j ≠ 0 → j ≠ 6 → j ≠ 13 → t.regs j = r j) := by
  x86_block mapped
  rw [success, ite_eq_right (by decide)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [Barrier.above, ite_eq_right (by simpa using size)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [version, op, ite_eq_left (by decide)]
  x86_block mapped
  obtain ⟨exactOp, le, nonneg, high⟩ := small bound
  rw [exactOp, ite_eq_left (by simpa using le)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [active, ite_eq_right (by decide)]
  x86_block mapped
  rw [ite_eq_left (by simpa using nonneg)]
  x86_block mapped
  simp only [decide_eq_true_eq, high]
  split
  case' isTrue => refine ⟨(ex.2 1094 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  case' isFalse => refine ⟨(ex.2 1721 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  all_goals
    intro j j0 j6 j13
    simp [put_apply, j0, j6, j13]

namespace Numeric

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core

variable {live : Word → Prop} {s t u : State} {low buf fresh stack ret err : Word}
  {response : State → Option State}

/-- A checked prefix leaves the recorded allocation request unchanged. -/
theorem ViaNew.prepend {entry link sp size ptr : Word}
    (via : ViaNew p live response entry link sp size ptr t u)
    (run : CheckedTrace p s t) : ViaNew p live response entry link sp size ptr s u := by
  obtain ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply, resume, result, rest⟩ := via
  exact ⟨call, back, run.trans path, pc, mapped, ex, top, ret, arg, reply, resume, result, rest⟩

/-- Both allocations can follow a checked prefix with no runtime calls. -/
theorem Both.prepend (via : Both p live response base low buf fresh t u)
    (run : CheckedTrace p s t) : Both p live response base low buf fresh s u := by
  obtain ⟨mid, first, second⟩ := via
  exact ⟨mid, first.prepend run, second⟩

/-- For opcode 80 + n with n at most 16, the active path reaches
the dispatch table at offset 1094 without changing memory or the
live stack, frame and script registers. -/
theorem dispatchNumber {regs : Nat → Word}
    (bound : n ≤ 16)
    (frame : ExitFrame p m base sp fs ret err r)
    (bp : regs 5 = sp + 1840)
    (success : regs 0 = 1) (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (op : readLE m (sp + 180#64) 4 = BitVec.ofNat 64 (80 + n))
    (noData : readLE m (sp + 296#64) 8 = 0) :
    ∃ rs flags, CheckedTrace p ⟨base + 533, regs, f, m, fs⟩ ⟨base + 1094, rs, flags, m, fs⟩ ∧
      rs 6 = BitVec.ofNat 64 (80 + n) ∧ rs 4 = regs 4 ∧ rs 5 = regs 5 ∧ rs 12 = regs 12 := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520 := by
    rw [frame.empty, noData]
    decide
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, path, dest, opcode, tls, same, keep⟩ :=
    afterRead (fs := fs) (f := f) code bp frame.access success version active size op (by omega) ex
  dsimp only at dest opcode tls same keep
  rw [ite_eq_left (by omega)] at dest
  subst pc mem seg
  exact ⟨rs, flags, path, opcode, keep 4 (by decide) (by decide) (by decide),
    keep 5 (by decide) (by decide) (by decide), keep 12 (by decide) (by decide) (by decide)⟩

/-- A successful read of the last positive constant in an active base
script leads to a checked return with the encoded value on the stack. -/
theorem returns_afterRead {regs : Nat → Word} {canary : Word}
    (pos : 0 < n) (bound : n ≤ 16)
    (frame : ExitFrame p m base sp fs ret err r)
    (reserved : LiveExit live base sp stack err)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (final : readLE m (sp + 184#64) 8 = readLE m (sp + 144#64) 8)
    (balanced : (readLE m (sp + 96#64) 4).truncate 32 = 0)
    (success : regs 0 = 1) (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (op : readLE m (sp + 180#64) 4 = BitVec.ofNat 64 (80 + n))
    (noData : readLE m (sp + 296#64) 8 = 0)
    (tab : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable
      (base + 1094 + 0x45e312#64 + BitVec.ofNat 64 (4 * (n + 1))) 4)
    (depth : sp = low + 136) (write : UserSpan p.writable (sp - 8) 8)
    (number : Number.Inputs p (serializerLive live low) (pushLink m low (base + 1094 + 1159))
      (arguments regs low (sp + 352#64) (BitVec.ofNat 64 n)) (base + 1094 + -0x726) low fs canary)
    (safe : Stable live (base + 1094) low (sp + 352#64) stack fs (sp + 160#64))
    (move : StackMove.Inputs p live (pushLink m low (base + 1094 + 1174))
      (arguments regs low stack (sp + 352#64)) (base + 1094 + -0x1f76) (low + 32) fs canary)
    (empty : Output.Header m stack 0 0 0) (ptr : readLE m (sp + 160#64) 8 = stack)
    (first : Number.Runtime p (serializerLive live low) response (base + 1094 + -0x726) low
      ⟨base + 533, regs, f, m, fs⟩)
    (second : SecondRuntime p live response (base + 1094) low ⟨base + 533, regs, f, m, fs⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1094) low buf fresh ⟨base + 533, regs, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧
      Returned p live low sp stack fs ret err r m n buf fresh after := by
  obtain ⟨rs, flags, path, opcode, stackReg, frameReg, _⟩ :=
    dispatchNumber (f := f) bound frame bp success version active op noData
  obtain ⟨before, after, buf, fresh, via, dec, step, done⟩ :=
    returns_push (response := response) (f := flags) (canary := canary)
      pos bound frame reserved (stackReg.trans top) (frameReg.trans bp) final balanced opcode tab
      read depth write
      ⟨number.code, number.alloc, number.exec, number.entry, number.stack, number.aligned,
       number.frame, number.read, number.write, number.link, number.key, number.output⟩ safe
      ⟨move.code, move.alloc, move.exec, move.entry, move.stack, move.aligned, move.frame,
       move.read, move.write, move.link, move.key, move.output, move.source⟩ empty ptr
      (fun s run => first s (path.trans run))
      (fun b s via => second b s (via.prepend path))
  exact ⟨before, after, buf, fresh, via.prepend path, dec, step, done⟩

end Numeric

end BtcLean.Impl.ISA.X86.Eval
