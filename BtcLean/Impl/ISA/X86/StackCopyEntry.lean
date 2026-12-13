import BtcLean.Impl.ISA.X86.VectorFrame
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # Copying the first empty item on x86-64

  The caller passes an empty stack with three null pointers and the
  address of an empty byte vector. The first element requires a new
  allocation with room for exactly one vector header.

  Checked claims:
  * The prologue saves the six registers and TLS canary.
  * The growth calculation requests 24 bytes and pushes the linked return PC.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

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
  readLE m (sp + 104#64) 8 = r 15 ∧ readLE m (sp + 96#64) 8 = r 14 ∧
  readLE m (sp + 88#64) 8 = r 13 ∧ readLE m (sp + 80#64) 8 = r 12 ∧
  readLE m (sp + 72#64) 8 = r 5 ∧ readLE m (sp + 64#64) 8 = r 3 ∧
  readLE m (sp + 48#64) 8 = canary

/-- The stack and cursor are null. The caller passes the source
pointer in RDX and the insertion position in RSI. -/
def Initial (sp : Word) (r regs : Nat → Word) : Prop :=
  regs 4 = sp + 8 ∧ regs 5 = 0 ∧ regs 12 = 0 ∧ regs 7 = r 7 ∧
  regs 0 = 0 ∧ regs 6 = 0

set_option maxHeartbeats 1400000 in
-- Include the six saves and both spills before computing the new capacity.
/-- Copy insertion on a null stack starts with two null iterators.
The caller registers, TLS word and source pointer are saved. -/
theorem start (mapped : Mapped base coreAMD64StackCopy m)
    (safe : DisjointRead sp 112 base coreAMD64StackCopy.size)
    (write : UserSpan p.writable sp 112) (stack : r 4 = sp + 112)
    (vec : UserSpan p.readable (r 7) 24) (outside : DisjointRead sp 112 (r 7) 24)
    (empty : Output.Header m (r 7) 0 0 0) (pos : r 6 = 0)
    (tls : UserSpan p.readable (fs + 40) 8) (apart : DisjointRead sp 112 (fs + 40) 8)
    (value : readLE m (fs + 40) 8 = canary)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 89 ∧ t.fsBase = fs ∧ Initial sp r t.regs ∧
      Framed m t.mem sp 112 ∧ Saved t.mem sp canary r ∧
      readLE t.mem (sp + 16#64) 8 = r 2) := by
  have initial : Framed m m sp 112 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  x86_block mapped
  iterate 6 x86_save mapped safe stack write
  rename_i after pushes
  x86_frame stack
  have front : UserSpan p.readable (r 7) 8 := by simpa using vec.field 0 8 (by decide)
  simp only [addZero]
  refine ⟨Spend.xSlot vec (by decide), front, ?_⟩
  obtain ⟨first, finish, _⟩ := VectorFrame.header pushes outside empty
  rw [finish, first]
  x86_save mapped safe stack write
  rename_i now stored
  refine ⟨tls, ?_⟩
  erw [stored _ _ apart, value]
  x86_save mapped safe stack write
  rename_i current filled
  have bound : 89 < coreAMD64StackCopy.size := by decide +kernel
  refine ⟨(ex.2 89 bound).1, _, .refl, rfl, rfl, ?_, filled, ?_⟩
  · simp (config := { decide := true }) only [Initial, put_apply, ↓reduceIte, pos, and_true]
    rfl
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight, true_and]

/-- The two empty ranges, insertion position and destination survive
in callee-saved registers during allocation. -/
def Pending (r regs : Nat → Word) : Prop :=
  regs 5 = 0 ∧ regs 12 = 0 ∧ regs 13 = r 7 ∧ regs 14 = 0 ∧ regs 3 = 0

/-- The linked copy helper calls the mapped operator new. -/
theorem new_address (bias : Word) :
    bias + coreAMD64StackCopyBase + 0x33d460 = bias + coreAMD64OperatorNewBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The first element requires a single 24-byte allocation. The helper
saves the capacity in elements and pushes the precise return word. -/
theorem request (mapped : Mapped base coreAMD64StackCopy m)
    (safe : DisjointRead sp 112 base coreAMD64StackCopy.size)
    (read : UserSpan p.readable sp 112)
    (write : UserSpan p.writable sp 112) (init : Initial sp r regs)
    (saved : Saved m sp canary r) (src : readLE m (sp + 16#64) 8 = r 2)
    (target : (base + 0x33d460).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 89, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 0x33d460 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 7 = 24 ∧
      readLE t.mem sp 8 = base + 540 ∧ Pending r t.regs ∧
      readLE t.mem (sp + 16#64) 8 = r 2 ∧ readLE t.mem (sp + 24#64) 8 = 1 ∧
      Framed m t.mem sp 112 ∧ Saved t.mem sp canary r) := by
  obtain ⟨stack, bp, first, arg, size, cursor⟩ := init
  have initial : Framed m m sp 112 := fun _ _ _ => rfl
  x86_block mapped
  simp (config := { decide := true }) only [bp, first, arg, size, cursor, ↓reduceIte, put_apply,
    true_and]
  x86_save mapped safe stack write
  rename_i image frame
  rw [first]
  x86_block image
  x86_block image
  x86_frame stack
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [Scan.read_eight, ite_eq_left (by decide)]
  simp (config := { decide := true }) only [put_apply, ↓reduceIte, true_and, BitVec.add_assoc,
    BitVec.reduceAdd]
  x86_save mapped safe stack write
  rename_i current kept
  x86_block current
  x86_frame stack
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, rfl, rfl, ?_, rfl,
    ?_, ?_, ?_, ?_, Framed.write (by decide) kept, ?_⟩
  · exact BitVec.add_zero sp
  · dsimp only
    rw [BitVec.add_zero, Scan.read_eight]
    rfl
  · simp (config := { decide := true }) only [Pending, put_apply, ↓reduceIte, bp, first,
      and_true]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, src]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
    rfl
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field]
    exact saved

end BtcLean.Impl.ISA.X86.StackCopy
