import BtcLean.Impl.ISA.X86.ExecuteStripTest

/-!
  # Continuing a separator-free token scan

  Checked claims:
  * A nil output skips the append and returns to the loop header
    with the tokenizer and program untouched.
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

/-- A nonmatching opcode and a nil output force another tokenizer call. -/
theorem stripAgain
    (mapped : Mapped btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw m)
    (ex : UserSpan p.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
    (read : UserSpan p.readable sp 240) (top : r 4 = sp + 8)
    (empty : readLE m (sp + 176#64) 8 = 0)
    (one : readLE m (sp + 64#64) 8 = 0) (two : readLE m (sp + 56#64) 8 = 0) :
    CheckedArrives p ⟨btcdAMD64RemoveOpcodeRawBase + 421, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveOpcodeRawBase + 168 ∧ t.mem = m ∧
      StripReady t.regs sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, empty]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, one, two]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), ?_⟩
  x86_block mapped
  x86_block mapped 168
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), by dsimp only; decide, _, .refl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, top⟩, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
