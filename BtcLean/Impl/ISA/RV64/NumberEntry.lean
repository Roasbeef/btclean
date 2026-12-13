import BtcLean.Impl.ISA.RV64.Guard
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.RV64.StackSpill
import BtcLean.Impl.ISA.RV64.GetOp

/-!
  # RV64 Script number serialization

  Core returns a byte vector through the address in a0. The serializer
  saves its caller in the upper part of a 144-byte frame. The low 24
  bytes hold the growing vector.

  Checked claims:
  * A nonzero number takes the encoding branch after the guard load.
  * Values 1 through 16 reach operator new with a one-byte request.
  * With the original saves and guard intact, the epilogue returns the
    vector address and restores the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Number

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {base sp guard canary : Word}

/-- The prologue saves the return address, all twelve saved registers and the canary. -/
def Saved (m : Memory) (sp canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 136#64) 8 = r 1 ∧
  readLE m (sp + 128#64) 8 = r 8 ∧
  readLE m (sp + 120#64) 8 = r 9 ∧
  readLE m (sp + 112#64) 8 = r 18 ∧
  readLE m (sp + 104#64) 8 = r 19 ∧
  readLE m (sp + 96#64) 8 = r 20 ∧
  readLE m (sp + 88#64) 8 = r 21 ∧
  readLE m (sp + 80#64) 8 = r 22 ∧
  readLE m (sp + 72#64) 8 = r 23 ∧
  readLE m (sp + 64#64) 8 = r 24 ∧
  readLE m (sp + 56#64) 8 = r 25 ∧
  readLE m (sp + 48#64) 8 = r 26 ∧
  readLE m (sp + 40#64) 8 = r 27 ∧
  readLE m (sp + 24#64) 8 = canary

/-- These operands survive the prologue on entry to the encoding branch. -/
def Pending (sp guard : Word) (r regs : Nat → Word) : Prop :=
  regs 2 = sp ∧ regs 3 = r 3 ∧ regs 4 = r 4 ∧ regs 18 = r 10 ∧
  regs 23 = guard ∧ regs 11 = r 11

set_option maxHeartbeats 1900000 in
-- Check the thirteen saves and guard spill in a single activation record.
/-- A nonzero argument reaches the encoding branch with the caller saved.
All writes lie within the serializer frame. -/
theorem start (mapped : Text.Mapped base coreRV64ScriptNum m)
    (safe : DisjointRead sp 144 base coreRV64ScriptNum.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 144) (num : r 11 ≠ 0)
    (cell : DataAccess p.readable (base + 0x6bbc54#64) 8)
    (ptr : readLE m (base + 0x6bbc54#64) 8 = guard)
    (cellSafe : DisjointRead sp 144 (base + 0x6bbc54#64) 8)
    (valid : DataAccess p.readable guard 8)
    (value : readLE m guard 8 = canary)
    (guardSafe : DisjointRead sp 144 guard 8)
    (ex : TextAccess p base coreRV64ScriptNum.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 106 ∧ Pending sp guard r t.regs ∧
      Framed m t.mem sp 144 ∧ Saved t.mem sp canary r) := by
  have initial : Framed m m sp 144 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i first f
  refine ⟨cell, ?_⟩
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [f _ _ cellSafe, ptr]
  iterate 12 rv_spill mapped safe stack write aligned
  rename_i tmp g
  refine ⟨valid, ?_⟩
  rw [g _ _ guardSafe, value]
  rv_spill mapped safe stack write aligned
  rename_i last done
  rw [ite_eq_left (by simpa using num)]
  refine ⟨_, .refl, rfl, ⟨BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl⟩, done, ?_⟩
  dsimp only
  simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight, true_and]

/-- These registers carry the number, caller and destination across operator new. -/
def Across (sp guard : Word) (r regs : Nat → Word) : Prop :=
  regs 2 = sp ∧ regs 3 = r 3 ∧ regs 4 = r 4 ∧ regs 18 = r 10 ∧ regs 23 = guard ∧
  regs 9 = r 11 ∧ regs 20 = r 11 ∧ regs 21 = 0 ∧ regs 22 = 0 ∧
  regs 25 = 1 ∧ regs 26 = r 11

private theorem magnitude {n : Nat} (bound : n ≤ 16) :
    let x := BitVec.ofNat 64 n
    let mask := x.sshiftRight 63
    (mask ^^^ x) - mask = x ∧ x &&& 255 = x := by
  interval_cases n <;> decide

set_option maxHeartbeats 1000000 in
-- Reduce the initial vector stores and the linked growth branches together.
/-- At the first allocation the request is one byte, the link points to the
next instruction and the writes on this branch are confined to the local vector. -/
theorem request {n : Nat} (bound : n ≤ 16) (num : r 11 = BitVec.ofNat 64 n)
    (mapped : Text.Mapped base coreRV64ScriptNum m)
    (safe : DisjointRead sp 144 base coreRV64ScriptNum.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (live : Pending sp guard r regs) (ex : TextAccess p base coreRV64ScriptNum.size) :
    CheckedArrives p ⟨base + 106, regs, m⟩ (fun t =>
      t.pc = base + 0x20f8ca ∧ t.regs 1 = base + 192 ∧ t.regs 10 = 1 ∧
      Across sp guard r t.regs ∧ Framed m t.mem sp 24) := by
  obtain ⟨stack, gp, tp, vec, ptr, arg⟩ := live
  have initial : Framed m m sp 24 := fun _ _ _ => rfl
  have safe' : DisjointRead sp 24 base coreRV64ScriptNum.size :=
    fun i hi => le_trans (by decide : 24 ≤ 144) (safe i hi)
  rv_block mapped
  rw [stack, ← BitVec.add_zero sp]
  iterate 3 rv_spill mapped safe' stack write aligned
  rename_i cur done
  rv_block cur
  rv_block cur
  rv_block cur
  rv_block cur
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [Guard.aligned_add ex.1 (by decide)]
  simp only [BitVec.add_zero] at done ⊢
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, done⟩
  obtain ⟨mag, byte⟩ := magnitude bound
  simp (config := { decide := true }) only [Across, put_apply, ↓reduceIte, stack, gp,
    tp, vec, ptr, arg, num, mag, byte, true_and]

set_option maxHeartbeats 1200000 in
-- Check the guard comparison and all restores through the compressed return.
/-- With the saved guard unchanged the epilogue restores the original registers,
returns the output vector address in a0 and leaves memory unchanged. -/
theorem cleanup (mapped : Text.Mapped base coreRV64ScriptNum m)
    (access : Span p.readable sp 144) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 144) (link : r 1 &&& ~~~1 = r 1)
    (valid : DataAccess p.readable guard 8) (check : readLE m guard 8 = canary)
    (saved : Saved m sp canary r)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4)
    (vec : regs 18 = r 10) (ptr : regs 23 = guard)
    (ex : TextAccess p base coreRV64ScriptNum.size) :
    Returns p ⟨base + 60, regs, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = r 10 ∧ t.mem = m) := by
  obtain ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, copy⟩ := saved
  change RunToRetC (some p) _ _
  have exec : Need (some p) (fun p => TextAccess p base coreRV64ScriptNum.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, ptr]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), valid, ?_⟩
  erw [check, copy, BitVec.xor_self, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, vec]
  iterate 13 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte, gp,
    tp, stack, true_and]
  have dest : readLE m (sp + 136) 8 &&& ~~~1 = r 1 := by
    erw [ra]
    exact link
  exact ⟨dest, ⟨ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.Number
