import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.RV64.StackSpill
import BtcLean.Impl.ISA.RV64.GetOp
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.SpendImages

/-!
  # Short scripts in the linked RV64 template checks

  For zero through three script bytes, the witness and P2SH helpers
  can decide from the raw prevector size alone. Short external scripts
  carry a size bias of 29.

  Checked claims:
  * The verifier and both helpers share a load bias and guard pointer.
  * Both linked calls return false without reading any script bytes.
  * Each guard check and register restore uses the original saved word.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {base sp guard : Word} {r : Nat → Word} {m : Memory} {p : Permissions}

/-- The two calls reach the pinned routines. Both load the same guard
pointer as VerifyScript. -/
theorem shapeLocations (bias : Word) :
    let base := bias + coreRV64VerifyScriptBase
    base + 0x5504 = bias + coreRV64IsPayToScriptHashBase ∧
    base + 0x5ab2 = bias + coreRV64IsWitnessProgramBase ∧
    base + 0x5504 + 0x6b1602 = base + 0x6b6b06 ∧
    base + 0x5ab2 + 0x6b1054 = base + 0x6b6b06 := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A raw size for zero through three bytes in either storage layout. -/
def ShortSize (v : Word) : Prop :=
  v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 29 ∨ v = 30 ∨ v = 31 ∨ v = 32

/-- For either storage mode, representing at most three bytes puts
the prevector in one of the eight short size cases. -/
theorem shortSize {obj data : Word} {n : Nat}
    (storage : Core.Storage m obj data n) (bound : n ≤ 3) :
    ShortSize (readLE m (obj + 28) 4) := by
  rcases storage with ⟨raw, _⟩ | ⟨raw, _⟩ <;>
    rw [raw] <;> interval_cases n <;> unfold ShortSize <;> decide

/-- Each template check returns false to its link and only writes
its own private stack frame. -/
def ShortReturn (r : Nat → Word) (m : Memory) (sp : Word) (n : Nat) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ Framed m t.mem sp n

/-- IsPayToScriptHash rejects any script of at most three bytes
in either storage mode. Only the private 32-byte frame may change. -/
theorem shortP2SH (mapped : Text.Mapped base coreRV64IsPayToScriptHash m)
    (safe : DisjointRead sp 32 base coreRV64IsPayToScriptHash.size)
    (read : Span p.readable sp 32) (write : Span p.writable sp 32)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 32)
    (link : r 1 &&& ~~~1 = r 1)
    (cell : DataAccess p.readable (base + 0x6b1602#64) 8)
    (ptr : readLE m (base + 0x6b1602#64) 8 = guard)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 32 guard 8)
    (length : DataAccess p.readable (r 10 + 28) 4)
    (short : ShortSize (readLE m (r 10 + 28) 4))
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size) :
    Returns p ⟨base, r, m⟩ (ShortReturn r m sp 32) := by
  change RunToRetC (some p) _ _
  have exec : Need (some p) (fun p => TextAccess p base coreRV64IsPayToScriptHash.size) :=
    Need.some.mpr ex
  have initial : Framed m m sp 32 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, ptr]
  refine ⟨cell, length, valid, ?_⟩
  iterate 2 rv_spill mapped safe stack write aligned
  rename_i now frame
  let raw := (readLE m (r 10 + 28) 4).truncate 32 |>.signExtend 64
  have not23 : raw ≠ 23 := by
    unfold raw
    rcases short with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have not52 : raw ≠ 52 := by
    unfold raw
    rcases short with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  by_cases external : (28 : Word).toNat < raw.toNat
  case' pos =>
    rw [ite_eq_left (by simpa [raw] using external)]
    rv_block now
    rw [ite_eq_left (by simpa [raw] using not52)]
  case' neg =>
    rw [ite_eq_right (by simpa [raw] using external)]
    rv_block now
    rw [ite_eq_right (by simpa [raw] using not23)]
  all_goals
    rv_block now
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), valid, ?_⟩
    rw [frame _ _ apart]
    simp (disch := decide) only [BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight,
      BitVec.xor_self]
    rw [ite_eq_right (by decide)]
    rv_block now
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    simp (config := { decide := true }) only [GetOp.Restored, ShortReturn, put_apply,
      ↓reduceIte, BitVec.reduceAdd, Scan.read_eight, link, stack, true_and, and_true]
    exact ⟨rfl, frame⟩

set_option maxHeartbeats 1600000 in
-- The helper saves the link, six registers and its guard before the size test.
/-- IsWitnessProgram rejects a script of at most three bytes even
when the object uses external storage. Only its private frame can change. -/
theorem shortWitness (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (safe : DisjointRead sp 96 base coreRV64IsWitnessProgram.size)
    (read : Span p.readable sp 96) (write : Span p.writable sp 96)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 96)
    (link : r 1 &&& ~~~1 = r 1)
    (cell : DataAccess p.readable (base + 0x6b1054#64) 8)
    (cellGap : DisjointRead sp 96 (base + 0x6b1054#64) 8)
    (sizeGap : DisjointRead sp 96 (r 10 + 28) 4)
    (ptr : readLE m (base + 0x6b1054#64) 8 = guard)
    (valid : DataAccess p.readable guard 8) (apart : DisjointRead sp 96 guard 8)
    (length : DataAccess p.readable (r 10 + 28) 4)
    (short : ShortSize (readLE m (r 10 + 28) 4))
    (ex : TextAccess p base coreRV64IsWitnessProgram.size) :
    Returns p ⟨base, r, m⟩ (ShortReturn r m sp 96) := by
  change RunToRetC (some p) _ _
  have exec : Need (some p) (fun p => TextAccess p base coreRV64IsWitnessProgram.size) :=
    Need.some.mpr ex
  have initial : Framed m m sp 96 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i first firstFrame
  refine ⟨length, cell, ?_⟩
  simp only [BitVec.reduceAdd, firstFrame _ _ cellGap, firstFrame _ _ sizeGap, ptr]
  refine ⟨valid, ?_⟩
  rw [firstFrame _ _ apart]
  iterate 7 rv_spill mapped safe stack write aligned
  rename_i now frame
  let raw := (readLE m (r 10 + 28) 4).truncate 32 |>.signExtend 64
  by_cases external : (28 : Word).toNat < raw.toNat
  case' pos =>
    rw [ite_eq_left (by simpa [raw] using external)]
    rv_block now
    have outside : (38 : Word).toNat < (((raw + -33).truncate 32).signExtend 64).toNat := by
      unfold raw
      rcases short with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    rw [ite_eq_right (by simpa [raw] using outside)]
  case' neg =>
    rw [ite_eq_right (by simpa [raw] using external)]
    rv_block now
    have small : raw.toNat ≤ (3 : Word).toNat := by
      unfold raw at external ⊢
      rcases short with h | h | h | h | h | h | h | h <;> rw [h] at external ⊢ <;>
        first | decide | exact absurd external (by decide)
    rw [ite_eq_left (by simpa [raw] using small)]
  all_goals
    rv_block now
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), valid, ?_⟩
    rw [frame _ _ apart]
    simp (disch := decide) only [BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight,
      BitVec.xor_self]
    rw [ite_eq_right (by decide)]
    rv_block now
    iterate 7 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    simp (config := { decide := true }) (disch := decide) only [GetOp.Restored,
      ShortReturn, put_apply, ↓reduceIte, DisjointRead.read_field, BitVec.reduceAdd,
      Scan.read_eight, link, stack, true_and, and_true]
    exact ⟨rfl, frame⟩

end BtcLean.Impl.ISA.RV64.Verify
