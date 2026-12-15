import BtcLean.Impl.ISA.X86.ExecuteCloneActive
import BtcLean.Impl.ISA.X86.ExecuteCloneTestRows

/-!
  # Choosing the next output row

  Checked claims:
  * After the signed count test the table load and byte access
    reach the unsigned bound against the output allocation.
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

/-- Both array lengths admit the current slot, and the actual
pointer reaches the source before any new record is written. -/
theorem cloneOutputTest
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (active : (r 1).toInt < (r 2).toInt)
    (fits : (r 1).toNat < (r 7).toNat)
    (slot : UserSpan p.readable (r 6 + 8 * r 1) 8)
    (first : UserSpan p.readable (readLE m (r 6 + 8 * r 1) 8) 1) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 640, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 665 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧
      t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 1 = r 1 ∧ t.regs 11 = readLE m (r 6 + 8 * r 1) 8 ∧ t.mem = m) := by
  x86_block mapped
  rw [ite_eq_right (by simpa using active)]
  x86_block mapped
  simp only [zeroAdd, addZero, cloneScale]
  refine ⟨slot, first, ?_⟩
  rw [ite_eq_right (by simpa using fits)]
  exact ⟨(ex.2 665 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
