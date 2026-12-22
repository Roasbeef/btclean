import BtcLean.Impl.ISA.X86.ExecuteParseError

/-!
  # x86-64 return of the checker error through the byte parser

  Checked claims:
  * The non-nil interface takes the encoding-error branch before
    either parser helper runs.
  * The parser returns zero for the method and forwards both
    interface words through its saved verifier link.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {sp : Word}

/-- Given the script-error table, the parser's error block restores
the verifier caller and forwards the table and object unchanged. -/
theorem derParser
    (code : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (read : UserSpan p.readable sp 200) (top : r 4 = sp + 56)
    (saved : readLE m (sp + 136#64) 8 = btcdAMD64ParseBaseSigVerifierBase + 118)
    (tag : r 0 = btcdAMD64ErrorITabBase) :
    RunToRet (some p) ⟨btcdAMD64ParseBaseSigAndPubkeyBase + 269, r, f, m, fs⟩
      (fun t => t.pc = btcdAMD64ParseBaseSigVerifierBase + 118 ∧ t.regs 4 = sp + 144 ∧
        t.regs 5 = readLE m (sp + 128) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
        t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧ t.regs 0 = 0 ∧
        t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 1 = r 3) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
        btcdAMD64ParseBaseSigAndPubkey.size) := Need.some.mpr ex
  x86_block code
  rw [tag, ite_eq_left (by decide)]
  x86_block code
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by rw [saved]; decide, saved, rfl, rfl, tag⟩

end BtcLean.Impl.ISA.X86.Execute
