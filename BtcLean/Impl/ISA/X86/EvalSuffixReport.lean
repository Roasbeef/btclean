import BtcLean.Impl.ISA.X86.EvalTruncatedReturn
import BtcLean.Impl.ISA.X86.EvalPayloadExcessRelease

/-!
  # Reporting a failed read with a live temporary vector

  The failed AL test branches to the same status store as an initial
  failure. Stop at the shared cleanup entry. The reader still owns a
  buffer, so the next branch must reach sized delete.

  Checked claims:
  * The checked path writes status 15 and clears the result in R14.
  * Both alternate stack pointers are zero at the cleanup entry.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)
open Truncated (writeError)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {base sp fs err : Word}
  {regs : Nat → Word} {f : Flags}

private def piece := isa_region coreAMD64EvalScript 2137 44
private def handler := piece.val
private theorem handler_eq : handler = region coreAMD64EvalScript 2137 44 := piece.property

private theorem report (mapped : Mapped base handler m)
    (ex : UserSpan p.executable base handler.size)
    (access : UserSpan p.readable sp 1848) (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (slot : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (out : err ≠ 0 → Output p sp err 4) (valid : (base + -793).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, regs, f, m, fs⟩ (fun t =>
      t.pc = base + -793 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 14 = 0 ∧ t.mem = writeError m err) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  iterate 3 refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [slot, alt, last]
  by_cases nz : err = 0
  · subst nz
    rw [ite_eq_left (by decide)]
    exact ⟨valid, _, .refl, rfl, rfl, top, bp, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using nz)]
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨(out nz).1, ?_⟩
  have current := mapStore (v := 15) mapped ex (out nz).1
  x86_block current
  refine ⟨valid, _, .refl, rfl, rfl, top, bp, rfl, rfl, rfl, ?_⟩
  simp only [writeError, nz, ↓reduceIte]

/-- The checked AL test and handler reach the cleanup block with the
false result, the optional bad-opcode write and the same stack pointer. -/
theorem reportFailure (image : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (top : regs 4 = sp)
    (bp : regs 5 = sp + 1840) (no : regs 0 = 0)
    (slot : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0) (out : err ≠ 0 → Output p sp err 4) :
    CheckedArrives p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 1344 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 14 = 0 ∧ t.mem = writeError m err) := by
  have code := region_mapped image 0 2048
  have ex := region_span exec (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at code ex
  have tail := region_mapped image 2137 44
  have fetch := region_span exec (show 2137 + 44 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [← handler_eq] at tail fetch
  have offset : base + 2137#64 + -793 = base + 1344 := by rw [BitVec.add_assoc]; rfl
  x86_block code
  rw [no, ite_eq_left (by decide)]
  have path := report (fs := fs) (f := .logic false 0) (regs := put regs 13 0)
    tail fetch access top bp slot alt last out
    (by rw [offset]; exact (ex.2 1344 (by decide +kernel)).1)
  rw [addZero, offset] at path
  exact path

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
