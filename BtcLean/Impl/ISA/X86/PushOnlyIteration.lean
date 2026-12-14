import BtcLean.Impl.ISA.X86.PushOnlyEntry

/-!
  # Checked exits from x86-64 IsPushOnlyScript

  A successful Next publishes a pointer to the decoded opcode.
  The scanner compares the opcode itself to OP_16, including
  OP_RESERVED among the pushes. At exhaustion it checks the
  tokenizer's error interface.

  Checked claims:
  * An opcode above OP_16 returns false immediately. Otherwise the
    loop calls Next again with the same receiver and a fresh link.
  * An exhausted tokenizer with a nil error makes the scanner return true.
-/

namespace BtcLean.Impl.ISA.X86.PushOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Scan (NextAccess Clear outerSpan callSpan)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 16384

/-- The scanner and Next have access to their linked text, stack,
guard, input bytes and opcode records. -/
structure Access (p : Permissions) (sp g data : Word) (bytes : List UInt8) : Prop
    extends NextAccess p sp g data bytes where
  /-- The push-only scanner is executable. -/
  scan : UserSpan p.executable btcdAMD64PushOnlyBase btcdAMD64PushOnly.size
  /-- Neither frame overlaps the scanner. -/
  scanText : Clear sp btcdAMD64PushOnlyBase btcdAMD64PushOnly.size

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g data fs : Word} {bytes : List UInt8}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

/-- A scanner return restores the caller, including the zero
vector required for subsequent Go calls. -/
def Returned (sp ra bp g fs : Word) (keep : Memory → Prop) (b : Bool) (s : State) : Prop :=
  Scan.Returned sp ra bp g fs keep b s ∧ s.regs 46 = 0 ∧ s.regs 47 = 0

/-- A stopped tokenizer with a nil error leads to a checked true
return through the saved caller PC. -/
theorem returnTrue (h : Access p sp g data bytes)
    (mapped : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (stack : r 4 = sp) (saved : readLE m (sp + 96) 8 = bp)
    (link : readLE m (sp + 104) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0)
    (stop : r 0 = 0) (clear : readLE m (sp + 80) 8 = 0) :
    RunToRet (some p) ⟨btcdAMD64PushOnlyBase + 91, r, f, m, fs⟩
      (Returned sp ra bp (r 14) fs (fun out => out = m) true) := by
  have ex : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64PushOnlyBase btcdAMD64PushOnly.size) :=
    Need.some.mpr h.scan
  have read := outerSpan h.read
  x86_block mapped
  rw [stop, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, clear, stop, BitVec.reduceAdd]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have target : (readLE m (sp + 104) 8).toNat < 2 ^ 47 := by rwa [link]
  exact ⟨target, ⟨link, rfl, saved, rfl, rfl, rfl, rfl⟩, low, high⟩

/-- A published opcode at most OP_16 leads to the next tokenizer
call. A larger opcode makes the scanner return false at once. -/
theorem testOpcode (h : Access p sp g data bytes)
    (mapped : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (stack : r 4 = sp) (saved : readLE m (sp + 96) 8 = bp)
    (link : readLE m (sp + 104) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0)
    (yes : r 0 = 1) (op : UInt8) (ptr : readLE m (sp + 48) 8 = record btcdAMD64OpcodesBase op)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase) :
    CheckedArrives p ⟨btcdAMD64PushOnlyBase + 91, r, f, m, fs⟩ (fun t =>
      if op.toNat ≤ 0x60 then
        t.pc = btcdAMD64NextBase ∧ t.regs 4 = sp - 8 ∧ t.regs 0 = sp + 8 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
        t.mem = store64 m (sp - 8) (btcdAMD64PushOnlyBase + 91)
      else
        RunToRet (some p) t (Returned sp ra bp (r 14) fs (fun out => out = m) false)) := by
  have text := h.scan
  have read := outerSpan h.read
  x86_block mapped
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  have opcode := (live.2 op).1
  simp only [zeroAdd, addZero, stack, ptr, readByte, opcode]
  refine ⟨Spend.xSlot read (by decide), h.opcode op, ?_⟩
  have check :
      (decide ((op.toBitVec.zeroExtend 64 <<< 56).toNat <
        ((96 : BitVec 8).zeroExtend 64 <<< 56).toNat) ||
        (op.toBitVec.zeroExtend 64 <<< 56 == (96 : BitVec 8).zeroExtend 64 <<< 56)) = true ↔
      op.toNat ≤ 0x60 := by
    rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, ← le_iff_lt_or_eq]
    change (op.toBitVec.zeroExtend 64 <<< 56).toNat ≤ 96 * 2 ^ 56 ↔ _
    have eq : (op.toBitVec.zeroExtend 64).toNat = op.toNat := by simp
    rw [BitVec.toNat_shiftLeft]
    have := op.toNat_lt
    omega
  by_cases small : op.toNat ≤ 0x60
  · rw [ite_eq_left (check.mpr small)]
    x86_block mapped
    simp only [zeroAdd, stack]
    refine ⟨callSpan h.write, ?_, _, .refl, ?_⟩
    · dsimp only
      decide
    dsimp only
    rw [ite_eq_left small]
    exact ⟨rfl, rfl, rfl, rfl, rfl, low, high, rfl⟩
  rw [ite_eq_right (mt check.mp small)]
  refine ⟨?_, _, .refl, ?_⟩
  · dsimp only
    decide
  dsimp only
  rw [ite_eq_right small]
  have ex : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64PushOnlyBase btcdAMD64PushOnly.size) :=
    Need.some.mpr text
  x86_block mapped
  simp only [stack, BitVec.reduceAdd]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have target : (readLE m (sp + 104) 8).toNat < 2 ^ 47 := by rwa [link]
  exact ⟨target, ⟨link, rfl, saved, rfl, rfl, rfl, rfl⟩, low, high⟩

end BtcLean.Impl.ISA.X86.PushOnly
