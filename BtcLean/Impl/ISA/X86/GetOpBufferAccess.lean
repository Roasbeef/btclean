import BtcLean.Impl.ISA.X86.GetOpRuntime

/-!
  # Permissions for the x86-64 reader's allocation calls

  The helper calls use two spill slots and one return address below
  them. The reader can perform unaligned loads, but each helper still
  requires a stack pointer congruent to eight modulo sixteen on entry.

  Checked claims:
  * The call slots cover both spills and the link pushed by CALL.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- Each byte of a fresh allocation has the requested permission and
lies in the low canonical half of the address space. -/
def UserPermit (permit : Word → Prop) (x : Word) : Prop :=
  x.toNat < 2 ^ 47 ∧ permit x

/-- The linked reader can reach both runtime entries, save its
operands and return PC and replace the vector header. -/
structure BufferAccess (p : Permissions) (base sp vec : Word) : Prop where
  /-- The linked reader is executable. -/
  text : UserSpan p.executable base coreAMD64GetOp.size
  /-- The linked allocation entry is executable. -/
  new : UserSpan p.executable (newPC base) coreAMD64OperatorNew.size
  /-- The linked sized delete entry is executable. -/
  delete : UserSpan p.executable (deletePC base) coreAMD64SizedDelete.size
  /-- The pushed return address has the System V entry alignment. -/
  aligned : (sp - 8).toNat % 16 = 8
  /-- The spills and the link occupy readable and writable bytes. -/
  stack : UserSpan p.readable (sp - 8) 24 ∧ UserSpan p.writable (sp - 8) 24
  /-- The vector header allows all three pointer loads and stores. -/
  header : UserSpan p.readable vec 24 ∧ UserSpan p.writable vec 24

/-- The stack area covers the two saved words and the link immediately below them. -/
theorem callSlots {sp : Word} {permit : Word → Prop}
    (access : UserSpan permit (sp - 8) 24) :
    UserSpan permit sp 16 ∧ UserSpan permit (sp - 8) 8 := by
  have slots := access.field 8 16 (by decide)
  rw [show sp - 8 + BitVec.ofNat 64 8 = sp from BitVec.sub_add_cancel _ _] at slots
  exact ⟨slots, by simpa using access.field 0 8 (by decide)⟩

end BtcLean.Impl.ISA.X86.GetOp
