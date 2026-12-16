import BtcLean.Impl.ISA.X86.ExecuteWireAmountFill

/-!
  # The x86-64 output amount call

  Checked claims:
  * The loaded method receives the original digest pointer and scratch slice.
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

/-- The measured interface slot selects SHA Write. The caller forwards
the actual buffer and both bounds and pushes the error test at +109. -/
theorem wireAmountCall
    (mapped : Mapped btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf.size)
    (slot : UserSpan p.readable (r 0 + 24) 8)
    (method : readLE m (r 0 + 24) 8 = btcdAMD64ShaWriteBase)
    (push : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨btcdAMD64WriteTxOutBufBase + 91, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaWriteBase ∧ t.regs 2 = btcdAMD64ShaWriteBase ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 3 ∧ t.regs 3 = r 8 ∧ t.regs 1 = r 9 ∧ t.regs 7 = r 10 ∧
      t.mem = storeLE 8 m (r 4 - 8) (btcdAMD64WriteTxOutBufBase + 109)) := by
  x86_block mapped
  simp only [zeroAdd, method]
  exact ⟨slot, push, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
