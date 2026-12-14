import BtcLean.Impl.ISA.X86.ExecuteEqualCompare

/-!
  # The x86-64 opcodeEqual result branches

  Checked claims:
  * Zero in AL takes the no-allocation branch with an empty slice.
  * One in AL reaches the one-byte allocation request and the
    resumed path fills that byte with the value one.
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
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The equality test returning false supplies a nil slice to the
common push code without any intervening runtime call. -/
theorem equalFalse
    (mapped : Mapped btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (no : (r 0).truncate 8 = 0) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualBase + 118, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeEqualBase + 153 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 0 ∧ t.regs 1 = 0 ∧ t.mem = m) := by
  x86_block mapped
  rw [no, ite_eq_right (by decide)]
  x86_block mapped
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The match branch obtains its one-byte array type from the linked
instruction and calls newobject with a return link at +142. -/
theorem equalTrue
    (mapped : Mapped btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (write : UserSpan p.writable sp 512) (top : r 4 = sp + 296)
    (yes : (r 0).truncate 8 = 1) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualBase + 118, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewObjectBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64TrueTypeBase ∧
      t.mem = storeLE 8 m (sp + 288) (btcdAMD64OpcodeEqualBase + 142)) := by
  x86_block mapped
  rw [yes, ite_eq_left (by decide)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  dsimp only
  decide

/-- The allocation pointer receives byte one and becomes the data
pointer of a one-byte slice in the common continuation. -/
theorem equalByte
    (mapped : Mapped btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (write : UserSpan p.writable ptr 1) (dst : r 0 = ptr) :
    CheckedArrives p ⟨btcdAMD64OpcodeEqualBase + 142, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeEqualBase + 153 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 1 ∧ t.regs 1 = ptr ∧ t.mem = storeLE 1 m ptr 1) := by
  x86_block mapped
  simp only [dst, zeroAdd, addZero]
  refine ⟨write, ?_⟩
  have image := mapped.afterStore 1 1 (missesText write ex)
  x86_block image 153
  simp only [dst]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
