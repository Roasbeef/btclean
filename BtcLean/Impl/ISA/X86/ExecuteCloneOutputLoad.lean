import BtcLean.Impl.ISA.X86.ExecuteCloneOutputTest

/-!
  # Reading the amount and script together

  Checked claims:
  * The four source words are read before the first output write.
  * R12 preserves the slot and CX scales by the 32-byte stride.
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

/-- The indexed source supplies the output amount and the three
script words. The first store writes just the amount. -/
theorem cloneOutputLoad {src dst : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (read : UserSpan p.readable src 32) (write : UserSpan p.writable dst 32)
    (fromPtr : r 11 = src) (toPtr : r 0 + (r 1 <<< 5) = dst) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 665, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 695 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧
      t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 12 = r 1 ∧ t.regs 1 = r 1 <<< 5 ∧ t.regs 8 = dst ∧
      t.regs 15 = readLE m (src + 16) 8 ∧ t.regs 3 = readLE m (src + 24) 8 ∧
      t.regs 11 = readLE m (src + 8) 8 ∧ t.mem = storeLE 8 m dst (readLE m src 8)) := by
  x86_block mapped
  simp only [zeroAdd, addZero, fromPtr, toPtr]
  refine ⟨?_, read.field 16 8 (by decide), read.field 24 8 (by decide),
    read.field 8 8 (by decide), ?_, (ex.2 695 (by decide +kernel)).1, _, .refl, ?_⟩
  · simpa using read.field 0 8 (by decide)
  · simpa using write.field 0 8 (by decide)
  repeat' first | exact toPtr | rfl | constructor

end BtcLean.Impl.ISA.X86.Execute
