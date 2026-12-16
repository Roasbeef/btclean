import BtcLean.Impl.ISA.X86.ExecuteWireTagSelect

/-!
  # The linked little-endian x86-64 call

  Checked claims:
  * The matched pointer selects the measured method and the actual loaded uint32 value.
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

/-- After checking the descriptor, the encoder loads the method word
and calls the little-endian slot through R8. The pushed link is +1187. -/
theorem wireTagMethod
    (mapped : Mapped btcdAMD64BinaryFastBase btcdAMD64BinaryFast m)
    (ex : UserSpan p.executable btcdAMD64BinaryFastBase btcdAMD64BinaryFast.size)
    (read : UserSpan p.readable (r 9) 4)
    (cell : UserSpan p.readable (r 7 + 32) 8)
    (write : UserSpan p.writable (r 4 - 8) 8)
    (typ : r 8 = btcdAMD64Uint32TypeBase)
    (slot : readLE m (r 7 + 32) 8 = btcdAMD64PutUint32Base) :
    CheckedArrives p ⟨btcdAMD64BinaryFastBase + 1145, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PutUint32Base ∧ t.regs 4 = r 4 - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 6 ∧ t.regs 3 = r 0 ∧ t.regs 1 = r 3 ∧ t.regs 7 = r 1 ∧
      (t.regs 6).truncate 32 = (readLE m (r 9) 4).truncate 32 ∧
      t.mem = storeLE 8 m (r 4 - 8) (btcdAMD64BinaryFastBase + 1187)) := by
  x86_block mapped
  rw [typ, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, addZero, slot]
  refine ⟨read, cell, write, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  simp [put]

end BtcLean.Impl.ISA.X86.Execute
