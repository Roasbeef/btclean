import BtcLean.Impl.ISA.X86.ExecuteEqualStore

/-!
  # The x86-64 opcodeEqual return to OP_EQUALVERIFY

  Checked claims:
  * The linked epilogue clears the error, restores BP, consumes
    the checked link and resumes the outer handler at +37.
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

/-- The checked opcode handler returns nil and pops both saved words. -/
theorem leaveEqual {bp : Word}
    (mapped : Mapped btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual m)
    (ex : UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
    (read : UserSpan p.readable sp 120) (top : r 4 = sp)
    (saved : readLE m (sp + 104#64) 8 = bp)
    (link : readLE m (sp + 112#64) 8 = btcdAMD64OpcodeEqualVerifyBase + 37) :
    RunToRet (some p) ⟨btcdAMD64OpcodeEqualBase + 340, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeEqualVerifyBase + 37 ∧ t.regs 4 = sp + 120 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  have target : (readLE m (sp + 112#64) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

end BtcLean.Impl.ISA.X86.Execute
