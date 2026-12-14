import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.RV64.StackMoveEntry

/-!
  # The first RV64 stack insertion by copy

  OP_0 copies the reader's empty byte vector. The linked insertion
  helper first computes the stack size from the two cursors. When both
  cursors are null, it requests one element from operator new.

  Checked claims:
  * A full stack reaches the growth calculation with its exact depth.
  * The empty stack leads to a request for 24 bytes at the mapped allocator.
  * The epilogue checks the canary and restores the caller.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {base sp guard canary : Word}

/-- The link, register saves and guard occupy the upper 104 bytes. -/
def Saved (m : Memory) (sp canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 104) 8 = r 1 ∧
  readLE m (sp + 96#64) 8 = r 8 ∧
  readLE m (sp + 88) 8 = r 9 ∧
  readLE m (sp + 80#64) 8 = r 18 ∧
  readLE m (sp + 72) 8 = r 19 ∧
  readLE m (sp + 64) 8 = r 20 ∧
  readLE m (sp + 56#64) 8 = r 21 ∧
  readLE m (sp + 48) 8 = r 22 ∧
  readLE m (sp + 40) 8 = r 23 ∧
  readLE m (sp + 32) 8 = r 24 ∧
  readLE m (sp + 24) 8 = r 25 ∧
  readLE m (sp + 16) 8 = r 26 ∧
  readLE m (sp + 8) 8 = canary

/-- The stack pointer, guard and unsaved caller registers survive the helper. -/
def Kept (sp guard : Word) (r regs : Nat → Word) : Prop :=
  regs 2 = sp ∧ regs 3 = r 3 ∧ regs 4 = r 4 ∧ regs 21 = guard ∧ regs 27 = r 27

/-- At the growth branch the previous size is zero and the insertion
point is the end of a null stack. -/
def Pending (sp guard : Word) (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = 0 ∧ regs 18 = 0 ∧ regs 10 = r 10 ∧ regs 11 = 0 ∧
    regs 12 = r 12 ∧ regs 14 = 0x0555555555555555 ∧ regs 15 = 0

/-- The growth branch retains both ends of the old storage and
the count calculated from the byte distance. -/
def FullAt (sp guard beginPtr : Word) (n : Nat) (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = beginPtr + word (24 * n) ∧ regs 18 = beginPtr ∧
    regs 10 = r 10 ∧ regs 11 = beginPtr + word (24 * n) ∧ regs 12 = r 12 ∧
    regs 14 = 0x0555555555555555 ∧ regs 15 = word n

set_option maxHeartbeats 2400000 in
-- The prologue interleaves the caller saves with the vector loads and sizing arithmetic.
/-- A full vector within the Script limit reaches the capacity test
with the exact item count and the caller's register saves. -/
theorem startFull {beginPtr : Word} {n : Nat} (size : n ≤ 1000)
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (safe : DisjointRead sp 112 base coreRV64StackCopy.size)
    (write : Span p.writable sp 112) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 112)
    (vec : Span p.readable (r 10) 24) (va : (r 10).toNat % 8 = 0)
    (full : Output.Header m (r 10) beginPtr (beginPtr + word (24 * n)) (beginPtr + word (24 * n)))
    (apart : DisjointRead sp 112 (r 10) 24)
    (pos : r 11 = beginPtr + word (24 * n))
    (inv : Text.Mapped (base + 0x2f6bca#64) coreRV64InverseThree m)
    (invRead : DataAccess p.readable (base + 0x2f6bca#64) 8)
    (max : Text.Mapped (base + 0x2f9a5a#64) coreRV64VectorMax m)
    (maxRead : DataAccess p.readable (base + 0x2f9a5a#64) 8)
    (invSafe : DisjointRead sp 112 (base + 0x2f6bca#64) coreRV64InverseThree.size)
    (maxSafe : DisjointRead sp 112 (base + 0x2f9a5a#64) coreRV64VectorMax.size)
    (cell : DataAccess p.readable (base + 0x70719a#64) 8)
    (ptr : readLE m (base + 0x70719a#64) 8 = guard)
    (cellSafe : DisjointRead sp 112 (base + 0x70719a#64) 8)
    (valid : DataAccess p.readable guard 8)
    (value : readLE m guard 8 = canary)
    (guardSafe : DisjointRead sp 112 guard 8)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 78 ∧ FullAt sp guard beginPtr n r t.regs ∧
      Framed m t.mem sp 112 ∧ Saved t.mem sp canary r) := by
  have initial : Framed m m sp 112 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  rv_block mapped
  iterate 2 rv_spill mapped safe stack write aligned
  rename_i first f
  have head : DataAccess p.readable (r 10) 8 := ⟨va, by simpa using vec.field 0 8 (by decide)⟩
  have gap : DisjointRead sp 112 (r 10) 8 := by simpa using apart.field 0 8 (by decide)
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨Spend.rvSlot vec va (by decide) (by decide) (by decide), head, invRead, ?_⟩
  have tail : DisjointRead sp 112 (r 10 + 8) 8 := apart.field 8 8 (by decide)
  rw [f _ _ tail, f _ _ gap, full.1, full.2.1,
    StackMove.inverse (f.mapped invSafe inv)]
  rv_spill mapped safe stack write aligned
  rename_i second g
  simp only [BitVec.reduceAdd]
  rw [g _ _ cellSafe, ptr, g _ _ guardSafe, value]
  refine ⟨cell, valid, ?_⟩
  iterate 10 rv_spill mapped safe stack write aligned
  rename_i last done
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨maxRead, ?_⟩
  rw [StackMove.maximum (done.mapped maxSafe max)]
  have different : BitVec.ofNat 64 n ≠ 0x0555555555555555#64 := by
    intro h
    have bad := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at bad
    change n = 384307168202282325 at bad
    omega
  rw [Eval.count beginPtr (n := n) (by omega), ite_eq_right (by simpa using different)]
  refine ⟨_, .refl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, pos, rfl, rfl, rfl⟩, done, ?_⟩
  dsimp only
  simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight, true_and]

/-- A null stack reaches the growth calculation with count zero,
the checked maximum element count and the original caller saves. -/
theorem start (mapped : Text.Mapped base coreRV64StackCopy m)
    (safe : DisjointRead sp 112 base coreRV64StackCopy.size)
    (write : Span p.writable sp 112) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 112)
    (vec : Span p.readable (r 10) 24) (va : (r 10).toNat % 8 = 0)
    (empty : Output.Header m (r 10) 0 0 0) (apart : DisjointRead sp 112 (r 10) 24)
    (pos : r 11 = 0)
    (inv : Text.Mapped (base + 0x2f6bca#64) coreRV64InverseThree m)
    (invRead : DataAccess p.readable (base + 0x2f6bca#64) 8)
    (max : Text.Mapped (base + 0x2f9a5a#64) coreRV64VectorMax m)
    (maxRead : DataAccess p.readable (base + 0x2f9a5a#64) 8)
    (invSafe : DisjointRead sp 112 (base + 0x2f6bca#64) coreRV64InverseThree.size)
    (maxSafe : DisjointRead sp 112 (base + 0x2f9a5a#64) coreRV64VectorMax.size)
    (cell : DataAccess p.readable (base + 0x70719a#64) 8)
    (ptr : readLE m (base + 0x70719a#64) 8 = guard)
    (cellSafe : DisjointRead sp 112 (base + 0x70719a#64) 8)
    (valid : DataAccess p.readable guard 8)
    (value : readLE m guard 8 = canary)
    (guardSafe : DisjointRead sp 112 guard 8)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 78 ∧ Pending sp guard r t.regs ∧
      Framed m t.mem sp 112 ∧ Saved t.mem sp canary r) := by
  simpa [FullAt, Pending, word] using
    startFull (beginPtr := 0) (n := 0) (by decide) mapped safe write aligned stack vec va
      (by simpa [word] using empty) apart (by simpa [word] using pos) inv invRead max maxRead
      invSafe maxSafe cell ptr cellSafe valid value guardSafe ex

set_option maxHeartbeats 1700000 in
-- Discharge the guard comparison and all twelve reloads up to RET.
/-- The linked epilogue checks the saved guard and returns to the original
link with all ABI registers restored. -/
theorem cleanup (mapped : Text.Mapped base coreRV64StackCopy m)
    (access : Span p.readable sp 112) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 112) (link : r 1 &&& ~~~1 = r 1)
    (valid : DataAccess p.readable guard 8) (check : readLE m guard 8 = canary)
    (saved : Saved m sp canary r)
    (held : Kept sp guard r regs)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    Returns p ⟨base + 378, regs, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, ptr, s11⟩ := held
  obtain ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, copy⟩ := saved
  change RunToRetC (some p) _ _
  have exec : Need (some p) (fun p => TextAccess p base coreRV64StackCopy.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, ptr]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), valid, ?_⟩
  erw [check, copy, BitVec.xor_self, ite_eq_right (by decide)]
  rv_block mapped
  rw [top]
  iterate 12 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte, gp,
    tp, stack, true_and]
  have dest : readLE m (sp + 104) 8 &&& ~~~1 = r 1 := by
    erw [ra]
    exact link
  exact ⟨dest, ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩, trivial⟩


/-- The two constants and operator new refer to their pinned addresses at
the same relocation bias as the stack helper. -/
theorem addresses (bias : Word) :
    let base := bias + coreRV64StackCopyBase
    base + 0x2f6bca = bias + coreRV64InverseThreeBase ∧
    base + 0x2f9a5a = bias + coreRV64VectorMaxBase ∧
    base + 0x25ae10 = bias + coreRV64OperatorNewBase := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

/-- These registers carry the vector arguments across the allocation. -/
def Across (sp guard : Word) (r regs : Nat → Word) : Prop :=
  Kept sp guard r regs ∧ regs 8 = 0 ∧ regs 9 = 1 ∧ regs 18 = 0 ∧ regs 19 = r 10 ∧
    regs 22 = 0 ∧ regs 23 = 0 ∧ regs 24 = r 12

/-- A single element needs 24 bytes. The helper passes that size to
operator new, with a link to its insertion block. -/
theorem request (mapped : Text.Mapped base coreRV64StackCopy m)
    (pending : Pending sp guard r regs)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 78, regs, m⟩ (fun t =>
      t.pc = base + 0x25ae10 ∧ t.regs 1 = base + 446 ∧ t.regs 10 = 24 ∧
      Across sp guard r t.regs ∧ t.mem = m) := by
  obtain ⟨held, last, first, dst, point, src, cap, size⟩ := pending
  rv_block mapped
  rw [first, last, ite_eq_left (by decide)]
  rv_block mapped
  rw [size, ite_eq_right (by decide)]
  rv_block mapped
  rv_block mapped
  rw [cap, ite_eq_left (by decide)]
  rv_block mapped
  rv_block mapped
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, rfl⟩
  exact ⟨held, last, rfl, first, dst, point, by rw [point, first]; rfl, src⟩

/-- A nonempty stack at capacity doubles its count and carries
both old cursors to the linked operator new. -/
theorem requestFull {beginPtr : Word} {n : Nat}
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (state : FullAt sp guard beginPtr n r regs) (pos : 0 < n) (bound : n ≤ 1000)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 78, regs, m⟩ (fun t =>
      t.pc = base + 0x25ae10 ∧ t.regs 1 = base + 446 ∧ t.regs 10 = word (48 * n) ∧
      t.regs 8 = beginPtr + word (24 * n) ∧ t.regs 9 = word (2 * n) ∧
      t.regs 18 = beginPtr ∧ t.regs 19 = r 10 ∧ t.regs 22 = beginPtr + word (24 * n) ∧
      t.regs 23 = word (24 * n) ∧ t.regs 24 = r 12 ∧
      Kept sp guard r t.regs ∧ t.mem = m) := by
  obtain ⟨held, last, first, dst, point, src, cap, size⟩ := state
  have different : beginPtr ≠ beginPtr + word (24 * n) := by
    intro h
    have zero : word (24 * n) = 0 := by
      have eq := congrArg (fun v => v - beginPtr) h.symm
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at eq
      exact eq
    have bad := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at bad
    simp at bad
    omega
  rv_block mapped
  rw [first, last, ite_eq_right (by simp [different])]
  rv_block mapped
  have twice : word n + word n = word (2 * n) := by rw [two_mul, word, word, BitVec.ofNat_add]
  have value (k : Nat) (small : k ≤ 48000) : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [size, twice, value _ (by omega), value _ (by omega), ite_eq_right (by simp; omega)]
  rv_block mapped
  have nonzero : word (2 * n) ≠ 0 := by
    intro h
    have bad := congrArg BitVec.toNat h
    rw [value _ (by omega)] at bad
    simp at bad
    omega
  rw [ite_eq_left (by simpa using nonzero)]
  rv_block mapped
  rw [cap, value _ (by omega), ite_eq_left (by simp; omega)]
  rv_block mapped
  rv_block mapped
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, rfl, rfl, ?_, last, rfl, first, dst, point, ?_, src, held, rfl⟩
  · change (word (2 * n) <<< 1 + word (2 * n)) <<< 3 = word (48 * n)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, value (2 * n) (by omega),
      value (48 * n) (by omega), Nat.shiftLeft_eq]
    omega
  · change regs 11 - regs 18 = word (24 * n)
    rw [point, first, BitVec.add_comm, BitVec.add_sub_cancel]

end BtcLean.Impl.ISA.RV64.StackCopy
