import BtcLean.Impl.ISA.X86.ExecuteWireTagInspect

/-!
  # The fast x86-64 uint32 dispatch

  Checked claims:
  * The actual descriptor hash and slot 91 select the fast uint32 branch.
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

/-- The fast encoder reads the same descriptor hash as the size
helper. The seven transfer arguments remain live after the table jump. -/
theorem wireTagSelect
    (mapped : Mapped btcdAMD64BinaryFastBase btcdAMD64BinaryFast m)
    (ex : UserSpan p.executable btcdAMD64BinaryFastBase btcdAMD64BinaryFast.size)
    (read : UserSpan p.readable (btcdAMD64Uint32TypeBase + 16) 4)
    (cell : UserSpan p.readable btcdAMD64BinaryFastUint32Base 8)
    (typ : r 8 = btcdAMD64Uint32TypeBase)
    (hash : readLE m (btcdAMD64Uint32TypeBase + 16) 4 = 0x16d806e3)
    (slot : readLE m btcdAMD64BinaryFastUint32Base 8 = btcdAMD64BinaryFastBase + 1145) :
    CheckedArrives p ⟨btcdAMD64BinaryFastBase + 115, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BinaryFastBase + 1145 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧
      t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, typ, hash]
  refine ⟨read, cell, ?_, _, .refl, slot, by repeat' first | constructor | exact typ⟩
  change (readLE m btcdAMD64BinaryFastUint32Base 8).toNat < _
  rw [slot]
  decide

end BtcLean.Impl.ISA.X86.Execute
