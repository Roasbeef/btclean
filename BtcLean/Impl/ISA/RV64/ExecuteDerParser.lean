import BtcLean.Impl.ISA.RV64.ExecuteParseError

/-!
  # RV64 return of the checker error through the byte parser

  Checked claims:
  * The non-nil interface takes the encoding-error branch before
    either parser helper runs.
  * The parser returns zero for the method and forwards both
    interface words through its saved verifier link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp : Word}

/-- Given the script-error table, the parser's error block restores
the verifier caller and forwards the table and object unchanged. -/
theorem derParser
    (code : Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase
      btcdRV64ParseBaseSigAndPubkey.size)
    (top : r 2 = sp) (link : DataAccess p.readable sp 8)
    (saved : readLE m sp 8 = btcdRV64ParseBaseSigVerifierBase + 134)
    (tag : r 10 = btcdRV64ErrorITabBase) :
    RunToRet (some p) ⟨btcdRV64ParseBaseSigAndPubkeyBase + 222, r, m⟩
      (fun t => t.pc = btcdRV64ParseBaseSigVerifierBase + 134 ∧ t.regs 2 = sp + 80 ∧
        t.regs 27 = r 27 ∧ t.mem = m ∧ t.regs 10 = 0 ∧
        t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ParseBaseSigAndPubkeyBase
        btcdRV64ParseBaseSigAndPubkey.size) := Need.some.mpr ex
  rv_block code
  rw [tag, ite_eq_left (by decide)]
  rv_block code
  rw [top, saved]
  exact ⟨link, by decide, rfl, trivial, trivial, trivial, tag, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
