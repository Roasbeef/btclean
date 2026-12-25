import BtcLean.Impl.ISA.X86.ScanAccess

/-!
  # Checked exits from the x86-64 OP_SUCCESS scanner

  The low byte returned by Next gates the record and success-table
  reads. Both exits restore the saved frame pointer and consume the
  original return PC. A miss pushes a fresh link for the next call.

  Checked claims:
  * A false result returns zero without consulting the opcode.
  * A true result returns one on a live success flag and otherwise
    reaches Next with the original goroutine and zero-vector halves.
-/

namespace BtcLean.Impl.ISA.X86.Scan

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g data fs : Word} {bytes : List UInt8}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

private theorem flagsAddress (v : Word) :
    btcdAMD64ScanBase + (100#64 + (5#64 + (3#64 + (7#64 + (0x7ba42d + v))))) =
      btcdAMD64SuccessBase + v := by
  simp only [← BitVec.add_assoc]
  rfl

/-- The return also keeps the zero vector register that Go code expects. -/
def Restored (sp ra bp g fs : Word) (keep : Memory → Prop) (b : Bool) (s : State) : Prop :=
  Returned sp ra bp g fs keep b s ∧ s.regs 46 = 0 ∧ s.regs 47 = 0

/-- A false Boolean from Next returns zero through the saved link and
restores the caller's RBP, stack, goroutine and FS base. -/
theorem returnFalse (h : Access p sp g data bytes)
    (mapped : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (stack : r 4 = sp) (saved : readLE m (sp + 96) 8 = bp)
    (link : readLE m (sp + 104) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0) (stop : r 0 = 0) :
    RunToRet (some p) ⟨btcdAMD64ScanBase + 95, r, f, m, fs⟩
      (Restored sp ra bp (r 14) fs (fun out => out = m) false) := by
  have ex : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ScanBase btcdAMD64Scan.size) :=
    Need.some.mpr h.scan
  have read := outerSpan h.read
  x86_block mapped
  rw [stop, ite_eq_left (by decide)]
  x86_block mapped
  simp only [stack, BitVec.reduceAdd]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have target : (readLE m (sp + 104) 8).toNat < 2 ^ 47 := by rwa [link]
  exact ⟨target, ⟨link, rfl, saved, rfl, rfl, rfl, rfl⟩, low, high⟩

/-- A published opcode selects its actual linked success flag. A hit
restores the original caller with result one. A miss reaches the next
checked call with the same local receiver. -/
theorem testSuccess (h : Access p sp g data bytes)
    (mapped : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (stack : r 4 = sp) (saved : readLE m (sp + 96) 8 = bp)
    (link : readLE m (sp + 104) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0) (yes : r 0 = 1) (op : UInt8)
    (ptr : readLE m (sp + 48) 8 = record btcdAMD64OpcodesBase op)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase) :
    CheckedArrives p ⟨btcdAMD64ScanBase + 95, r, f, m, fs⟩ (fun t =>
      if Script.isOpSuccess op then
        RunToRet (some p) t (Restored sp ra bp (r 14) fs (fun out => out = m) true)
      else
        t.pc = btcdAMD64NextBase ∧ t.regs 4 = sp - 8 ∧ t.regs 0 = sp + 8 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
        t.mem = store64 m (sp - 8) (btcdAMD64ScanBase + 95)) := by
  have text := h.scan
  have read := outerSpan h.read
  x86_block mapped
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  obtain ⟨opcode, _, flag⟩ := live.2 op
  simp only [zeroAdd, addZero, stack, ptr, flagsAddress, readByte, opcode, flag]
  refine ⟨Spend.xSlot read (by decide), h.opcode op, h.hit op, ?_⟩
  by_cases foundOp : Script.isOpSuccess op = true
  · rw [ite_eq_left foundOp, ite_eq_right (by decide)]
    refine ⟨?_, _, .refl, ?_⟩
    · dsimp only
      decide
    dsimp only
    rw [ite_eq_left foundOp]
    have ex : Need (some p)
        (fun p => UserSpan p.executable btcdAMD64ScanBase btcdAMD64Scan.size) :=
      Need.some.mpr text
    x86_block mapped
    simp only [stack, BitVec.reduceAdd]
    iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
    have target : (readLE m (sp + 104) 8).toNat < 2 ^ 47 := by rwa [link]
    exact ⟨target, ⟨link, rfl, saved, rfl, rfl, rfl, rfl⟩, low, high⟩
  · rw [ite_eq_right foundOp, ite_eq_left (by decide)]
    x86_block mapped
    rw [stack]
    refine ⟨callSpan h.write, ?_, _, .refl, ?_⟩
    · dsimp only
      decide
    dsimp only
    rw [ite_eq_right foundOp]
    exact ⟨rfl, rfl, by simp [put_apply], rfl, rfl, low, high, rfl⟩

end BtcLean.Impl.ISA.X86.Scan
