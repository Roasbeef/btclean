import BtcLean.Impl.ISA.X86.EvalDupGrowCall

/-!
  # Releasing the x86-64 OP_DUP temporary

  On return from the growth helper, the interpreter reloads the
  start and capacity of the temporary. Its final jump leads back
  to the shared stack depth check.

  Checked claims:
  * The non-null temporary is passed to sized delete with its
    original length and return link.
  * The return site keeps the frame and script pointer intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs ptr old stack buf script : Word} {n : Nat}

/-- The checked delete call uses the temporary's reloaded start
and exact allocation length. The link returns to offset 6909. -/
theorem release (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable (sp - 8) 8)
    (head : Output.Header m (sp + 736#64) ptr (ptr + word n) (ptr + word n))
    (nonzero : ptr ≠ 0) (target : (base + 2960192).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 219, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2960192 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 7 = ptr ∧ t.regs 6 = word n ∧
      t.mem = storeLE 8 m (sp - 8) (base + 253)) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [head.1, ite_eq_right (by simpa using nonzero)]
  x86_block mapped
  have cap := head.2.2
  simp only [top, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at cap ⊢
  rw [cap, BitVec.add_comm ptr, BitVec.add_sub_cancel]
  exact ⟨Spend.xSlot access (by decide), write, target, _, .refl,
    rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩

/-- The delete continuation jumps directly to the combined depth
check at offset 638 with unchanged registers and memory. -/
theorem resume (mapped : Mapped base handler m)
    (next : (base + -6018).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 253, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6018 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  x86_block mapped
  exact ⟨next, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
