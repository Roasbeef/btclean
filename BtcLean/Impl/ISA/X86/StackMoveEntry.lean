import BtcLean.Impl.ISA.X86.VectorFrame
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # First move insertion on x86-64

  The caller passes an empty stack with three null pointers and the
  address of an existing byte vector. The first element requires a new
  allocation with room for exactly one vector header.

  Checked claims:
  * The prologue saves the six registers and TLS canary.
  * The growth calculation requests 24 bytes and pushes the linked return PC.
-/

namespace BtcLean.Impl.ISA.X86.StackMove

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m : Memory}
  {base sp fs canary : Word}

/-- The private frame holds all six callee saves and the canary. -/
def Saved (m : Memory) (sp canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 88#64) 8 = r 15 ∧ readLE m (sp + 80#64) 8 = r 14 ∧
  readLE m (sp + 72#64) 8 = r 13 ∧ readLE m (sp + 64#64) 8 = r 12 ∧
  readLE m (sp + 56#64) 8 = r 5 ∧ readLE m (sp + 48#64) 8 = r 3 ∧
  readLE m (sp + 32#64) 8 = canary

/-- At the capacity check, the insertion position and capacity are both
zero and the registers retain the two caller pointers. -/
def Initial (sp : Word) (r regs : Nat → Word) : Prop :=
  regs 4 = sp + 8 ∧ regs 5 = r 6 ∧ regs 12 = r 7 ∧ regs 7 = r 7 ∧
  regs 3 = 0 ∧ regs 6 = 0

set_option maxHeartbeats 1400000 in
-- Follow the six register pushes through the growth branch.
/-- A stack with a null header reaches the reallocation path with
the caller saves, canary and header intact. -/
theorem start (mapped : Mapped base coreAMD64StackMove m)
    (safe : DisjointRead sp 96 base coreAMD64StackMove.size)
    (write : UserSpan p.writable sp 96) (stack : r 4 = sp + 96)
    (vec : UserSpan p.readable (r 7) 24) (outside : DisjointRead sp 96 (r 7) 24)
    (empty : Output.Header m (r 7) 0 0 0)
    (tls : UserSpan p.readable (fs + 40) 8) (apart : DisjointRead sp 96 (fs + 40) 8)
    (value : readLE m (fs + 40) 8 = canary)
    (ex : UserSpan p.executable base coreAMD64StackMove.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 128 ∧ t.fsBase = fs ∧ Initial sp r t.regs ∧
      Framed m t.mem sp 96 ∧ Saved t.mem sp canary r) := by
  have initial : Framed m m sp 96 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  x86_block mapped
  iterate 6 x86_save mapped safe stack write
  rename_i after pushes
  x86_frame stack
  refine ⟨Spend.xSlot vec (by decide), Spend.xSlot vec (by decide), tls, ?_⟩
  obtain ⟨_, finish, limit⟩ := VectorFrame.header pushes outside empty
  rw [finish, limit]
  erw [pushes _ _ apart, value]
  x86_save mapped safe stack write
  rename_i current filled
  have bound : 128 < coreAMD64StackMove.size := by decide +kernel
  refine ⟨(ex.2 128 bound).1, _, .refl, rfl, rfl, ?_, filled, ?_⟩
  · simp (config := { decide := true }) only [Initial, put_apply, ↓reduceIte, and_true]
    rfl
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight, true_and]

/-- The allocator's saved registers hold the source and destination,
the two null iterators and a capacity of one vector. -/
def Pending (r regs : Nat → Word) : Prop :=
  regs 5 = r 6 ∧ regs 12 = r 7 ∧ regs 3 = 0 ∧ regs 13 = 0 ∧ regs 15 = 24

/-- The allocation call targets the pinned operator new at the same bias. -/
theorem new_address (bias : Word) :
    bias + coreAMD64StackMoveBase + 0x2d7bf0 = bias + coreAMD64OperatorNewBase := by
  rw [BitVec.add_assoc]
  rfl

/-- With an empty stack the growth calculation asks for exactly 24
bytes and pushes the return word at the bottom of the frame. -/
theorem request (mapped : Mapped base coreAMD64StackMove m)
    (safe : DisjointRead sp 96 base coreAMD64StackMove.size)
    (write : UserSpan p.writable sp 96) (init : Initial sp r regs)
    (saved : Saved m sp canary r) (vec : UserSpan p.readable (r 7) 24)
    (empty : Output.Header m (r 7) 0 0 0)
    (target : (base + 0x2d7bf0).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackMove.size) :
    CheckedArrives p ⟨base + 128, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 0x2d7bf0 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 7 = 24 ∧
      readLE t.mem sp 8 = base + 400 ∧ Pending r t.regs ∧
      readLE t.mem (sp + 16#64) 8 = 0 ∧ Framed m t.mem sp 96 ∧
      Saved t.mem sp canary r) := by
  obtain ⟨stack, src, dst, arg, fin, _⟩ := init
  have initial : Framed m m sp 96 := fun _ _ _ => rfl
  have front : UserSpan p.readable (r 7) 8 := by simpa using vec.field 0 8 (by decide)
  x86_block mapped
  simp only [arg, fin, zeroAdd, addZero]
  refine ⟨front, ?_⟩
  rw [empty.1, ite_eq_right (by decide)]
  x86_block mapped
  simp (config := { decide := true }) only [fin, ↓reduceIte, true_and, BitVec.add_assoc,
    put_apply]
  x86_block mapped
  x86_block mapped
  x86_save mapped safe stack write
  rename_i current kept
  x86_frame stack
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, rfl, rfl, ?_, rfl,
    ?_, ?_, ?_, Framed.write (by decide) kept, ?_⟩
  · exact BitVec.add_zero sp
  · dsimp only
    rw [BitVec.add_zero, Scan.read_eight]
    rfl
  · simp (config := { decide := true }) only [Pending, put_apply, ↓reduceIte, src, dst, fin,
      and_true]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
    rfl
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field]
    exact saved

end BtcLean.Impl.ISA.X86.StackMove
