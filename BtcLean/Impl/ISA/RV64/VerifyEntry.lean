import BtcLean.Impl.ISA.RV64.Guard
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.Initial
import BtcLean.Impl.ISA.Region
import BtcLean.Impl.ISA.RV64.StackSpill

/-!
  # The RV64 VerifyScript activation record

  The entry code saves the caller's registers and canary in a 720-byte
  frame. It passes the address of the static witness guard to the same
  helper used inside the interpreter.

  Checked claims:
  * The stack, guard indirection and saved argument accesses are permitted.
  * The prologue preserves all disjoint reads and reaches the first guard
    with both the link and guard address derived from the linked code.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base sp : Word}

/-- The entry range includes the default witness selection and empty-stack return. -/
def part := region coreRV64VerifyScript 0 612

variable {guard canary : Word}

/-- Saved return address, callee registers, and guard of the enclosing VerifyScript call. -/
def Saved (m : Memory) (sp canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 712#64) 8 = r 1 ∧
  readLE m (sp + 704#64) 8 = r 8 ∧
  readLE m (sp + 696#64) 8 = r 9 ∧
  readLE m (sp + 688#64) 8 = r 18 ∧
  readLE m (sp + 680#64) 8 = r 19 ∧
  readLE m (sp + 672#64) 8 = r 20 ∧
  readLE m (sp + 664#64) 8 = r 21 ∧
  readLE m (sp + 656#64) 8 = r 22 ∧
  readLE m (sp + 648#64) 8 = r 23 ∧
  readLE m (sp + 640#64) 8 = r 24 ∧
  readLE m (sp + 632#64) 8 = r 25 ∧
  readLE m (sp + 624#64) 8 = r 26 ∧
  readLE m (sp + 616#64) 8 = r 27 ∧
  readLE m (sp + 600#64) 8 = canary

/-- The interpreter arguments and guard pointer live across the witness check. -/
def Live (r : Nat → Word) (sp guard : Word) (out : Nat → Word) : Prop :=
  out 2 = sp ∧ out 3 = r 3 ∧ out 4 = r 4 ∧ out 8 = r 15 ∧ out 9 = r 13 ∧
  out 19 = r 10 ∧ out 20 = r 14 ∧ out 23 = r 11 ∧ out 24 = guard

set_option maxHeartbeats 2100000 in
-- Check all stores to the save area before the witness guard.
/-- The linked verifier saves its caller, reads the stack guard,
retains the witness pointer in s2 and passes the empty witness guard
address to the C++ acquisition helper. -/
theorem start (mapped : Text.Mapped base part m)
    (safe : DisjointRead sp 720 base part.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 720)
    (cell : DataAccess p.readable (base + 0x6b6b06#64) 8)
    (ptr : readLE m (base + 0x6b6b06#64) 8 = guard)
    (cellSafe : DisjointRead sp 720 (base + 0x6b6b06#64) 8)
    (valid : DataAccess p.readable guard 8)
    (value : readLE m guard 8 = canary)
    (guardSafe : DisjointRead sp 720 guard 8)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = (base + 0x20a4c8) &&& ~~~1 ∧ t.regs 1 = base + 102 ∧
      t.regs 10 = base + 0x6c32e6 ∧ t.regs 18 = r 12 ∧ Live r sp guard t.regs ∧
      Framed m t.mem sp 720 ∧ Saved t.mem sp canary r) := by
  have initial : Framed m m sp 720 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i first f
  refine ⟨cell, ?_⟩
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [f _ _ cellSafe, ptr]
  iterate 2 rv_spill mapped safe stack write aligned
  rename_i tmp g
  refine ⟨valid, ?_⟩
  rw [g _ _ guardSafe, value]
  iterate 11 rv_spill mapped safe stack write aligned
  rename_i last done
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ⟨BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩, done, ?_⟩
  dsimp only
  simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight, true_and]

end BtcLean.Impl.ISA.RV64.Verify
