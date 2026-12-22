import BtcLean.Impl.ISA.X86.EvalTruncatedFirst

/-!
  # The checked bad-opcode return on x86-64

  EvalScript branches from the failed reader test to the handler at
  offset 2137. The handler reports SCRIPT_ERR_BAD_OPCODE if requested.
  The common epilogue checks the guard and restores the caller.

  Checked claims:
  * The failed read bypasses the size and dispatch tests.
  * The linked error handler stores 15 at the supplied status address.
  * The checked RET returns false with the original caller registers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Truncated

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r regs : Nat → Word}
  {base sp fs err ret : Word}

private def piece := isa_region coreAMD64EvalScript 2137 44
private def handler := piece.val

private theorem handler_eq : handler = region coreAMD64EvalScript 2137 44 := piece.property

/-- A supplied error slot receives SCRIPT_ERR_BAD_OPCODE. -/
def writeError (m : Memory) (err : Word) : Memory :=
  if err = 0 then m else storeLE 4 m err 15

/-- Error reporting preserves reads outside the optional status slot. -/
theorem writeError_read {a : Word} {j : Nat}
    (safe : err ≠ 0 → DisjointRead err 4 a j) :
    readLE (writeError m err) a j = readLE m a j := by
  unfold writeError
  split
  · rfl
  rename_i present
  exact (safe present).read_store _ _

private theorem report (mapped : Mapped base handler m)
    (ex : UserSpan p.executable base handler.size)
    (access : UserSpan p.readable sp 1848) (bp : regs 5 = sp + 1840)
    (slot : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (out : err ≠ 0 → Output p sp err 4)
    (valid : (base + -793).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, regs, f, m, fs⟩ (fun t =>
      t.pc = base + -793 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 1840 ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 14 = 0 ∧ t.mem = writeError m err) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide),
    Spend.xSlot access (by decide), ?_⟩
  rw [slot, alt, last]
  by_cases nz : err = 0
  · subst nz
    rw [ite_eq_left (by decide)]
    exact ⟨valid, _, .refl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using nz)]
  x86_block mapped
  simp only [zeroAdd, VectorFrame.addZero]
  refine ⟨(out nz).1, ?_⟩
  have current := mapStore (v := 15) mapped ex (out nz).1
  x86_block current
  refine ⟨valid, _, .refl, rfl, rfl, bp, rfl, rfl, rfl, ?_⟩
  simp only [writeError, nz, ↓reduceIte]

/-- The false reader result leads to the optional error store and
a checked false return through the original canary and saved link. -/
theorem retire (frame : ExitFrame p m base sp fs ret err r)
    (bp : regs 5 = sp + 1840) (no : regs 0 = 0) :
    Returns p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 0 ∧
      t.mem = writeError m err) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have tail := region_mapped frame.image 2137 44
  have fetch := region_span frame.exec
    (show 2137 + 44 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [← handler_eq] at tail fetch
  have offset : base + 2137#64 + -793 = base + 1344 := by rw [BitVec.add_assoc]; rfl
  have test : CheckedArrives p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 2137 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 1840 ∧ t.mem = m) := by
    x86_block code
    rw [no, ite_eq_left (by decide)]
    exact ⟨(frame.exec.2 2137 (by decide +kernel)).1, _, .refl, rfl, rfl, bp, rfl⟩
  obtain ⟨_, ⟨pc, xs, g, h, seg⟩, step, addr, tls, rbp, same⟩ := test
  dsimp only at addr tls rbp same
  subst pc seg h
  obtain ⟨_, ⟨pc, ys, flags, heap, seg⟩, path, dest, thread, fp, cur, last, result, same⟩ :=
    report (fs := fs) (f := g) tail fetch frame.access rbp frame.slot frame.alt frame.last
      frame.out (by rw [offset]; exact (ex.2 1344 (by decide +kernel)).1)
  dsimp only at dest thread fp cur last result same
  rw [offset] at dest
  rw [VectorFrame.addZero] at path
  subst pc seg heap
  have ready : Retained p (writeError m err) sp fs ret r := by
    apply frame.kept.after
    · intro off lo hi
      exact writeError_read (fun nz => by simpa using (frame.out nz).2.field off.toNat 8 hi)
    · exact writeError_read (fun nz => (frame.apart nz).1)
    exact writeError_read (fun nz => (frame.apart nz).2)
  have vec : readLE (writeError m err) (sp + 288#64) 8 = 0 :=
    (writeError_read (fun nz => (frame.out nz).2.field 288 8 (by decide))).trans frame.empty
  exact Returns.prepend (step.trans path)
    (retireWith false (preserve path code ex) frame.access frame.stack ready fp cur last result
      vec ex)

end BtcLean.Impl.ISA.X86.Eval.Truncated
