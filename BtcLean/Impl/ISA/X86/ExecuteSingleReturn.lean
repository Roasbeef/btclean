import BtcLean.Impl.ISA.X86.ExecuteSingleCall

/-!
  # The linked exceptional digest store and return

  Checked claims:
  * The store sets one byte, then the callee sets length and capacity to 32
    and returns on the caller's own link.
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

/-- The checked MOVB touches just the byte at the returned pointer. -/
theorem singleStore
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (write : UserSpan p.writable (r 0) 1) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 87, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 90 ∧ t.mem = storeLE 1 m (r 0) 1 ∧
      t.regs = r ∧ t.fsBase = fs) := by
  x86_block mapped
  simp only [zeroAdd]
  erw [BitVec.add_zero (r 0)]
  exact ⟨write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The exceptional epilogue returns a full 32-byte slice at the
pointer in AX. It restores BP and returns to the linked +101 site. -/
theorem singleReturn
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable sp 256) (top : r 4 = sp + 8)
    (ret : readLE m (sp + 248#64) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101) :
    RunToRet (some p)
      ⟨btcdAMD64CalcSignatureHashBase + 90, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase + 101 ∧ t.regs 4 = sp + 256 ∧
      t.regs 5 = readLE m (sp + 240) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = r 0 ∧ t.regs 3 = 32 ∧ t.regs 1 = 32) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64CalcSignatureHashBase
        btcdAMD64CalcSignatureHash.size) := Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by rw [ret]; decide, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
