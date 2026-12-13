import BtcLean.Impl.ISA.RV64.Guard
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.RV64.StackSpill
import BtcLean.Impl.ISA.RV64.GetOp
import BtcLean.Impl.ISA.Core.Output

/-!
  # Growth from an empty RV64 interpreter stack

  Inserting a byte vector into a stack with no capacity takes the growth
  path in emplace_back. The stack size is measured in 24-byte elements.
  The linked function checks two read-only constants and saves the source
  pointer across operator new.

  Checked claims:
  * Three null stack pointers lead to the growth path.
  * The linked constants, size arithmetic and call set up a 24-byte request.
  * The epilogue checks the saved canary and restores the caller.
-/

namespace BtcLean.Impl.ISA.RV64.StackMove

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {base sp guard canary : Word}

/-- The save area contains the link, eight registers and a copy of the guard. -/
def Saved (m : Memory) (sp canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 104#64) 8 = r 1 ∧
  readLE m (sp + 96#64) 8 = r 8 ∧
  readLE m (sp + 88#64) 8 = r 18 ∧
  readLE m (sp + 80#64) 8 = r 19 ∧
  readLE m (sp + 72#64) 8 = r 20 ∧
  readLE m (sp + 64#64) 8 = r 21 ∧
  readLE m (sp + 56#64) 8 = r 22 ∧
  readLE m (sp + 48#64) 8 = r 23 ∧
  readLE m (sp + 40#64) 8 = r 24 ∧
  readLE m (sp + 24#64) 8 = canary

/-- These registers retain the guard pointer, stack and unsaved ABI values. -/
def Kept (sp guard : Word) (r regs : Nat → Word) : Prop :=
  regs 2 = sp ∧ regs 3 = r 3 ∧ regs 4 = r 4 ∧ regs 9 = r 9 ∧ regs 19 = guard ∧
  regs 25 = r 25 ∧ regs 26 = r 26 ∧ regs 27 = r 27

/-- The source and destination arguments are live and the current end is null. -/
def Pending (sp guard : Word) (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = 0 ∧ regs 18 = r 10 ∧ regs 10 = r 10 ∧ regs 11 = r 11

set_option maxHeartbeats 1450000 in
-- Check the save area and both vector reads before the growth branch.
/-- A null stack header leads to the growth block with all caller saves
in the private 112-byte frame. -/
theorem start (mapped : Text.Mapped base coreRV64StackMove m)
    (safe : DisjointRead sp 112 base coreRV64StackMove.size)
    (write : Span p.writable sp 112) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 112)
    (vec : Span p.readable (r 10) 24) (va : (r 10).toNat % 8 = 0)
    (empty : Output.Header m (r 10) 0 0 0) (apart : DisjointRead sp 112 (r 10) 24)
    (cell : DataAccess p.readable (base + 0x6bcf4a#64) 8)
    (ptr : readLE m (base + 0x6bcf4a#64) 8 = guard)
    (cellSafe : DisjointRead sp 112 (base + 0x6bcf4a#64) 8)
    (valid : DataAccess p.readable guard 8)
    (value : readLE m guard 8 = canary)
    (guardSafe : DisjointRead sp 112 guard 8)
    (ex : TextAccess p base coreRV64StackMove.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 112 ∧ Pending sp guard r t.regs ∧
      Framed m t.mem sp 112 ∧ Saved t.mem sp canary r) := by
  have initial : Framed m m sp 112 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i first f
  refine ⟨Spend.rvSlot vec va (by decide) (by decide) (by decide),
    Spend.rvSlot vec va (by decide) (by decide) (by decide), ?_⟩
  erw [f _ _ (apart.field 16 8 (by decide)), f _ _ (apart.field 8 8 (by decide)),
    empty.2.1, empty.2.2]
  rv_spill mapped safe stack write aligned
  rename_i second g
  refine ⟨cell, ?_⟩
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [g _ _ cellSafe, ptr]
  iterate 7 rv_spill mapped safe stack write aligned
  rename_i tmp h
  refine ⟨valid, ?_⟩
  rw [h _ _ guardSafe, value]
  rv_spill mapped safe stack write aligned
  rename_i last done
  refine ⟨_, .refl, rfl, ⟨⟨BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl⟩, done, ?_⟩
  dsimp only
  simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight, true_and]

set_option maxHeartbeats 1200000 in
-- Discharge the guard comparison and all nine reloads up to RET.
/-- The linked epilogue checks the saved guard and returns to the original
link with all ABI registers restored. -/
theorem cleanup (mapped : Text.Mapped base coreRV64StackMove m)
    (access : Span p.readable sp 112) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 112) (link : r 1 &&& ~~~1 = r 1)
    (valid : DataAccess p.readable guard 8) (check : readLE m guard 8 = canary)
    (saved : Saved m sp canary r)
    (held : Kept sp guard r regs)
    (ex : TextAccess p base coreRV64StackMove.size) :
    Returns p ⟨base + 76, regs, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, s1, ptr, s9, s10, s11⟩ := held
  obtain ⟨ra, s0, s2, s3, s4, s5, s6, s7, s8, copy⟩ := saved
  change RunToRetC (some p) _ _
  have exec : Need (some p) (fun p => TextAccess p base coreRV64StackMove.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, ptr]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), valid, ?_⟩
  erw [check, copy, BitVec.xor_self, ite_eq_right (by decide)]
  rv_block mapped
  rw [top]
  iterate 9 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte, gp,
    tp, stack, true_and]
  have dest : readLE m (sp + 104) 8 &&& ~~~1 = r 1 := by
    erw [ra]
    exact link
  exact ⟨dest, ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩, trivial⟩


/-- The two constants and operator new refer to their pinned addresses at
the same relocation bias as the stack helper. -/
theorem addresses (bias : Word) :
    let base := bias + coreRV64StackMoveBase
    base + 0x2ac97a = bias + coreRV64InverseThreeBase ∧
    base + 0x2af80a = bias + coreRV64VectorMaxBase ∧
    base + 0x210bc0 = bias + coreRV64OperatorNewBase := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

/-- The reciprocal load returns the pinned little-endian word. -/
theorem inverse {a : Word} (image : Text.Mapped a coreRV64InverseThree m) :
    readLE m a 8 = 0xaaaaaaaaaaaaaaab := by
  simp only [readLE]
  rw [image 0 (by decide), image 1 (by decide), image 2 (by decide), image 3 (by decide),
    image 4 (by decide), image 5 (by decide), image 6 (by decide), image 7 (by decide)]
  rfl

/-- The maximum count load returns the pinned little-endian word. -/
theorem maximum {a : Word} (image : Text.Mapped a coreRV64VectorMax m) :
    readLE m a 8 = 0x0555555555555555 := by
  simp only [readLE]
  rw [image 0 (by decide), image 1 (by decide), image 2 (by decide), image 3 (by decide),
    image 4 (by decide), image 5 (by decide), image 6 (by decide), image 7 (by decide)]
  rfl

/-- These registers remain live across the allocator call. -/
def Across (sp guard : Word) (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = 0 ∧ regs 18 = r 10 ∧ regs 21 = 0 ∧
  regs 23 = 24 ∧ regs 24 = 0

set_option maxHeartbeats 1300000 in
-- Check the vector growth arithmetic, both constants and the allocation link.
/-- The initial growth request is one 24-byte element. The caller saves
the source pointer at offset eight and sets the link to its reload block. -/
theorem request (mapped : Text.Mapped base coreRV64StackMove m)
    (safe : DisjointRead sp 112 base coreRV64StackMove.size)
    (write : Span p.writable sp 112) (aligned : sp.toNat % 8 = 0)
    (vec : DataAccess p.readable (r 10) 8) (empty : readLE m (r 10) 8 = 0)
    (inv : Text.Mapped (base + 0x2ac97a#64) coreRV64InverseThree m)
    (invRead : DataAccess p.readable (base + 0x2ac97a#64) 8)
    (max : Text.Mapped (base + 0x2af80a#64) coreRV64VectorMax m)
    (maxRead : DataAccess p.readable (base + 0x2af80a#64) 8)
    (pending : Pending sp guard r regs)
    (ex : TextAccess p base coreRV64StackMove.size) :
    CheckedArrives p ⟨base + 112, regs, m⟩ (fun t =>
      t.pc = base + 0x210bc0 ∧ t.regs 1 = base + 314 ∧ t.regs 10 = 24 ∧
      Across sp guard r t.regs ∧ t.mem = store64 m (sp + 8) (r 11)) := by
  obtain ⟨held, finish, dst, arg, src⟩ := pending
  have stack := held.1
  have initial : Framed m m sp 112 := fun _ _ _ => rfl
  rv_block mapped
  simp only [arg, finish, BitVec.reduceAdd, BitVec.reduceNeg]
  refine ⟨vec, invRead, maxRead, ?_⟩
  rw [empty, inverse inv, maximum max, ite_eq_right (by decide)]
  rv_block mapped
  rw [finish, ite_eq_left (by decide)]
  rv_block mapped
  rv_block mapped
  rv_block mapped
  rv_block mapped
  rv_block mapped
  rv_spill mapped safe stack write aligned
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, ?_⟩
  · exact ⟨held, finish, dst, rfl, rfl, rfl⟩
  · rw [src]

end BtcLean.Impl.ISA.RV64.StackMove
