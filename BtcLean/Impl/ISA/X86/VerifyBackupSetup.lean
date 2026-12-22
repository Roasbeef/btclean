import BtcLean.Impl.ISA.X86.VerifyBackupHeader

/-!
  # Dispatching the saved payload by its measured length

  The header is initialized before the verifier reloads the source
  length. The signed comparison separates a single byte from every
  permitted larger payload.

  Checked claims:
  * Both branches retain the original cursors and saved caller.
  * The new array header uses the reloaded length.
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

/-- The two measured source pointers give the same positive length
as the preceding allocation, selecting +1673 or +1386. -/
theorem backupSetup (mapped : Mapped base verdictCode m)
    (len : r 12 = word n) (pos : 0 < n) (bound : n ≤ 520)
    (dest : r 13 = dst) (new : r 0 = ptr)
    (read : UserSpan p.readable (r 3) 24) (write : UserSpan p.writable dst 24)
    (source : DisjointRead dst 24 (r 3) 24)
    (first : readLE m (r 3) 8 = buf) (last : readLE m (r 3 + 8) 8 = buf + word n)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1342, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n = 1 then 1673 else 1386) ∧
      t.fsBase = fs ∧ t.mem = backupHeader m dst ptr n ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 15 = r 15 ∧
      t.regs 3 = r 3 ∧ t.regs 13 = dst ∧ t.regs 14 = r 14 ∧
      t.regs 1 = ptr ∧ t.regs 6 = buf ∧ t.regs 12 = word n ∧
      t.flags = .compare true (word n) 1) := by
  have tail := Spend.xSlot (off := 16#64) (n := 8) write (by decide)
  have pair : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have head : UserSpan p.writable dst 8 := by simpa using write.field 0 8 (by decide)
  have mid := Spend.xSlot (off := 8#64) (n := 8) write (by decide)
  have src : UserSpan p.readable (r 3) 8 := by simpa using read.field 0 8 (by decide)
  have distance : buf + word n - buf = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_block mapped
  simp only [zeroAdd, len, new, dest, BitVec.add_comm (word n)]
  refine ⟨tail, ?_⟩
  have a := Eval.mapStore (v := ptr + word n) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero, dest]
  refine ⟨pair, ?_⟩
  have code : Mapped base verdictCode (backupHeader m dst ptr n) :=
    Eval.mapStore (Eval.mapStore a ex head) ex mid
  x86_block code
  simp only [zeroAdd, addZero]
  refine ⟨src, Spend.xSlot read (by decide), ?_⟩
  have start : DisjointRead dst 24 (r 3) 8 := by simpa using source.field 0 8 (by decide)
  have finish : DisjointRead dst 24 (r 3 + 8) 8 := source.field 8 8 (by decide)
  have keep := backupHeader_frame m dst ptr n
  rw [keep _ _ start, keep _ _ finish, first, last, distance]
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have test : (word n).toInt ≤ (1 : Word).toInt ↔ n = 1 := by
    rw [show (1 : Word).toInt = 1 from rfl]
    simp only [BitVec.toInt_eq_toNat_cond, size]
    omega
  by_cases one : n = 1
  · rw [ite_eq_left (by simpa using test.mpr one)]
    exact ⟨(ex.2 1673 (by decide +kernel)).1, _, .refl, by rw [ite_eq_left one]; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, dest, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using mt test.mp one)]
  exact ⟨(ex.2 1386 (by decide +kernel)).1, _, .refl, by rw [ite_eq_right one]; rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, dest, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify
