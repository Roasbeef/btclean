import BtcLean.Impl.ISA.X86.ExecutePatternCall

/-!
  # The linked pushEncoding epilogue

  Checked claims:
  * The result words and both saved frame words determine the
    checked RET to removeSignature with the complete push.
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

variable {bytes : List UInt8} {width total src : Word}

/-- The actual epilogue reads all three result words, restores BP and
consumes the link pushed by the removal helper. -/
theorem patternReturn (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding m)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (read : UserSpan p.readable sp 104) (top : r 4 = sp + 8)
    (ret : readLE m (sp + 96#64) 8 = btcdAMD64RemoveSignatureBase + 48) :
    RunToRet (some p) ⟨btcdAMD64PushEncodingBase + 325, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveSignatureBase + 48 ∧ t.regs 4 = sp + 104 ∧
      t.regs 5 = readLE m (sp + 88) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = readLE m (sp + 80) 8 ∧ t.regs 3 = readLE m (sp + 64) 8 ∧
      t.regs 1 = readLE m (sp + 72) 8) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64PushEncodingBase
        btcdAMD64PushEncoding.size) := Need.some.mpr ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by rw [ret]; decide, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
