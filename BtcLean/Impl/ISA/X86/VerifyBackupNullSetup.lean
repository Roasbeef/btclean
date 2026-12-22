import BtcLean.Impl.ISA.X86.VerifyCopyNull
import BtcLean.Impl.ISA.X86.VerifyBackupSetup

/-!
  # The x86-64 zero-length backup dispatch

  With a null payload pointer the repeated length test skips both
  the one-byte load and the external bulk copy.

  Checked claims:
  * The zero-length vector returns to the ordinary cursor advance with three null pointers.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs buf dst ptr : Word} {n : Nat}

/-- With a zero size and null pointer the repeated source read dispatches
directly to the finish-pointer store and leaves both cursors intact. -/
theorem backupNullSetup (mapped : Mapped base verdictCode m)
    (len : r 12 = 0) (dest : r 13 = dst) (new : r 1 = 0)
    (read : UserSpan p.readable (r 3) 24) (write : UserSpan p.writable dst 24)
    (source : DisjointRead dst 24 (r 3) 24)
    (first : readLE m (r 3) 8 = 0) (last : readLE m (r 3 + 8) 8 = 0)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1345, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1400 ∧ t.fsBase = fs ∧ t.mem = backupHeader m dst 0 0 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 15 = r 15 ∧
      t.regs 3 = r 3 ∧ t.regs 13 = dst ∧ t.regs 14 = r 14 ∧
      t.regs 1 = 0 ∧ t.regs 12 = 0) := by
  have tail := Spend.xSlot (off := 16#64) (n := 8) write (by decide)
  have pair : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have head : UserSpan p.writable dst 8 := by simpa using write.field 0 8 (by decide)
  have mid := Spend.xSlot (off := 8#64) (n := 8) write (by decide)
  have src : UserSpan p.readable (r 3) 8 := by simpa using read.field 0 8 (by decide)
  x86_block mapped
  simp only [zeroAdd, len, new, dest]
  refine ⟨tail, ?_⟩
  have a := Eval.mapStore (v := 0) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero, dest]
  refine ⟨pair, ?_⟩
  have code : Mapped base verdictCode (backupHeader m dst 0 0) :=
    Eval.mapStore (Eval.mapStore a ex head) ex mid
  x86_block code
  simp only [zeroAdd, addZero]
  refine ⟨src, Spend.xSlot read (by decide), ?_⟩
  have start : DisjointRead dst 24 (r 3) 8 := by simpa using source.field 0 8 (by decide)
  have finish : DisjointRead dst 24 (r 3 + 8) 8 := source.field 8 8 (by decide)
  have keep := backupHeader_frame m dst 0 0
  rw [keep _ _ start, keep _ _ finish, first, last, BitVec.sub_self]
  rw [ite_eq_left (show decide ((0#64).toInt ≤ (1 : Word).toInt) = true by decide)]
  x86_block code
  exact ⟨(ex.2 1400 (by decide +kernel)).1, _, .refl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, dest, rfl, new, rfl⟩

end BtcLean.Impl.ISA.X86.Verify
