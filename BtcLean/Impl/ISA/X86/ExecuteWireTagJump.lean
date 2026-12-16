import BtcLean.Impl.ISA.X86.ExecuteWireTagSpill

/-!
  # The x86-64 size dispatch

  Checked claims:
  * The descriptor hash picks cell 91, whose loaded target is the uint32 case.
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

/-- The measured hash, low-word shift and mask select cell 91.
The linked table supplies the branch target. -/
theorem wireTagJump
    (mapped : Mapped btcdAMD64BinaryDataSizeBase btcdAMD64BinaryDataSize m)
    (ex : UserSpan p.executable btcdAMD64BinaryDataSizeBase btcdAMD64BinaryDataSize.size)
    (read : UserSpan p.readable (btcdAMD64Uint32TypeBase + 16) 4)
    (cell : UserSpan p.readable btcdAMD64BinarySizeUint32Base 8)
    (typ : r 0 = btcdAMD64Uint32TypeBase)
    (hash : readLE m (btcdAMD64Uint32TypeBase + 16) 4 = 0x16d806e3)
    (slot : readLE m btcdAMD64BinarySizeUint32Base 8 = btcdAMD64BinaryDataSizeBase + 588) :
    CheckedArrives p ⟨btcdAMD64BinaryDataSizeBase + 19, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BinaryDataSizeBase + 588 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, typ, hash]
  refine ⟨read, cell, ?_, _, .refl, slot, by repeat' first |constructor | exact typ⟩
  change (readLE m btcdAMD64BinarySizeUint32Base 8).toNat < _
  rw [slot]
  decide

end BtcLean.Impl.ISA.X86.Execute
