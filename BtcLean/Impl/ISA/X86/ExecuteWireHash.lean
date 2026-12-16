import BtcLean.Impl.ISA.X86.ExecuteWireForward

/-!
  # The x86-64 outpoint to hash call

  Checked claims:
  * The checked indirect call forwards the 32-byte transaction ID to the loaded writer.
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

/-- The outpoint nil check and the actual method slot reach SHA Write.
The receiver is the writer's object, and the 32-byte slice starts at
the same input row. The measured continuation is at offset 66. -/
theorem wireHash
    (mapped : Mapped btcdAMD64WriteOutPointBufBase btcdAMD64WriteOutPointBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteOutPointBufBase btcdAMD64WriteOutPointBuf.size)
    (read : UserSpan p.readable (r 6) 1) (slot : UserSpan p.readable (r 0 + 24) 8)
    (method : readLE m (r 0 + 24) 8 = btcdAMD64ShaWriteBase)
    (push : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨btcdAMD64WriteOutPointBufBase + 43, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaWriteBase ∧ t.regs 2 = btcdAMD64ShaWriteBase ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 3 ∧ t.regs 3 = r 6 ∧ t.regs 1 = 32 ∧ t.regs 7 = 32 ∧
      t.mem = storeLE 8 m (r 4 - 8) (btcdAMD64WriteOutPointBufBase + 66)) := by
  x86_block mapped
  simp only [zeroAdd, addZero, method]
  exact ⟨read, slot, push, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
