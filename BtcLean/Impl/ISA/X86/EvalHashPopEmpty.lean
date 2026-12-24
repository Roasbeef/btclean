import BtcLean.Impl.ISA.X86.EvalHashReserve

/-!
  # Popping an empty HASH160 input on x86-64

  The top header has a null pointer. The generated destructor test
  branches over sized delete, with the shortened end already in RBX.
  The ordinary spare-capacity test then selects the retired header.

  Checked claims:
  * The null branch only shortens the vector and never calls sized delete.
  * The next request asks for exactly 20 bytes at +2969.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs array stack : Word}

private def nullPart := isa_region coreAMD64EvalScript 2843 44

/-- The end update and null test precede the sized-delete arguments. -/
def nullPopCode := nullPart.val

/-- These 44 bytes belong to the linked HASH160 continuation. -/
theorem nullPopCode_eq : nullPopCode = region coreAMD64EvalScript 2843 44 := nullPart.property

private def requestPart := isa_region coreAMD64EvalScript 2903 66

/-- The capacity test begins after the reload that follows sized delete. -/
def requestCode := requestPart.val

/-- These 66 bytes lead to the digest's operator new call. -/
theorem requestCode_eq : requestCode = region coreAMD64EvalScript 2903 66 := requestPart.property

/-- A null third item is removed by shortening the three-item vector. -/
theorem popNull (mapped : Mapped base nullPopCode m)
    (exec : UserSpan p.executable base nullPopCode.size)
    (bp : r 5 = sp + 1840) (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 72#64) (array + 96#64))
    (item : readLE m (array + 48#64) 8 = 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96)
    (user : (base + 60).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 60 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs 14 = stack ∧
      t.regs 3 = array + 48#64 ∧ t.regs 48 = r 48 ∧
      t.mem = storeLE 8 m (stack + 8) (array + 48#64)) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg, addZero]
  have first : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨Spend.xSlot frame (by decide), read.field 8 8 (by decide), first, ?_⟩
  rw [head.1, head.2.1, ite_eq_right (by simp)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨Spend.xSlot frame (by decide), slots.field 48 8 (by decide),
    write.field 8 8 (by decide), ?_⟩
  rw [item]
  have kept := Eval.mapStore (v := array + 48#64) mapped exec (write.field 8 8 (by decide))
  x86_block kept
  exact ⟨user, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl⟩

/-- The checked handler takes the spare-capacity branch with the retired
slot in RBX and measures the digest from its live vector. -/
theorem reserveNull {array buf : Word}
    (mapped : Mapped base requestCode m) (exec : UserSpan p.executable base requestCode.size)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (slot : r 3 = array + 48#64)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 48#64) (array + 96#64))
    (digest : Output.Header m (sp + 960#64) buf (buf + 20#64) (buf + 20#64))
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (write : UserSpan p.writable (array + 48#64) 24)
    (save : UserSpan p.writable (sp - 8) 8)
    (user : (base + 2970985).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2970985 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = array + 48#64 ∧ t.regs 7 = 20 ∧ t.regs 13 = 20 ∧
      t.regs 48 = r 48 ∧ t.mem = storeLE 8
        (StackCopy.cleared m (array + 48#64)) (sp - 8) (base + 66)) := by
  x86_block mapped
  simp only [bp, slot, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨Spend.xSlot frame (by decide), read.field 16 8 (by decide), ?_⟩
  rw [head.2.2, ite_eq_right (by simp)]
  x86_block mapped
  have distance : buf + 20#64 - buf = 20#64 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have finish := digest.2.1
  simp only [bp, slot, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at finish ⊢
  rw [finish, digest.1, distance]
  have hi := write.field 16 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hi
  have lo : UserSpan p.writable (array + 48#64) 8 := by simpa using write.field 0 8 (by decide)
  have mid := write.field 8 8 (by decide)
  refine ⟨Spend.xSlot frame (by decide), Spend.xSlot frame (by decide), hi, ?_⟩
  have a := Eval.mapStore (v := 0) mapped exec hi
  x86_block a
  simp only [slot, zeroAdd, addZero]
  refine ⟨by simpa using write.field 0 16 (by decide), ?_⟩
  have b := Eval.mapStore (v := 0) a exec lo
  have c := Eval.mapStore (v := 0) b exec mid
  x86_block c
  rw [ite_eq_right (by simp)]
  rw [BitVec.add_assoc array] at c
  x86_block c
  rw [distance, ite_eq_right (by decide)]
  x86_block c
  simp only [top]
  exact ⟨save, user, _, .refl, rfl, rfl, rfl, bp, rfl, slot, rfl, rfl, rfl,
    by simp [StackCopy.cleared, BitVec.add_assoc]⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
