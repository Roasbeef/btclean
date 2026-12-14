import BtcLean.Impl.ISA.X86.ExecuteEqualStart
import BtcLean.Impl.ISA.X86.ExecuteMemEqual

/-!
  # The two linked calls following the x86-64 equality pops

  Checked claims:
  * The first pointer and length survive in the frame while the
    method removes the second item.
  * With two 20-byte items the comparison calls runtime.memequal
    on both pointers and requests exactly 20 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The first popped slice supplies both saved operands. The
second request leaves these slots above the nipN link. -/
def equalSpill (m : Memory) (sp ptr len : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 360) len) (sp + 384) ptr)
    (sp + 288) (btcdAMD64OpcodeEqualBase + 79)

/-- The nil error from the first call reaches the second nipN
request on the saved receiver with index zero. -/
theorem equalNext
    (mapped : Mapped btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (safe : DisjointRead sp 512 btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (write : UserSpan p.writable sp 512) (read : UserSpan p.readable sp 512)
    (top : r 4 = sp + 296) (ok : r 7 = 0)
    (stack : readLE m (sp + 392) 8 = vm + 288) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualBase + 47, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = 0 ∧ t.mem = equalSpill m sp (r 0) (r 3)) := by
  x86_block mapped
  rw [ok, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have length := mapped.afterStore 8 (r 3) (safe.storeField 360 8 (by decide))
  x86_block length
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have pointer := length.afterStore 8 (r 0) (safe.storeField 384 8 (by decide))
  x86_block pointer
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · dsimp only
    decide
  · simp (disch := decide) only [DisjointRead.read_field]
    exact stack

/-- With two equal lengths the linked branch calls runtime.memequal
on the first and second pointers in that order. -/
theorem compareCall
    (mapped : Mapped btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (write : UserSpan p.writable sp 512) (read : UserSpan p.readable sp 512)
    (top : r 4 = sp + 296) (ok : r 7 = 0) (width : r 3 = 20)
    (first : readLE m (sp + 360) 8 = 20) (item : readLE m (sp + 384) 8 = ptr) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualBase + 79, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MemEqualBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = ptr ∧ t.regs 3 = r 0 ∧ t.regs 1 = 20 ∧
      t.mem = storeLE 8 m (sp + 288) (btcdAMD64OpcodeEqualBase + 118)) := by
  x86_block mapped
  rw [ok, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [first, width, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, item, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
