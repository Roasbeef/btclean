import BtcLean.Impl.ISA.RV64.ExecuteDerBox

/-!
  # RV64 DERSIG failure return

  The error constructors have separate continuations. Each loads
  the same interface table and forwards the converted data word.

  Checked claims:
  * The checker restores the original stack and returns the precise
    pair through its saved caller link at every failure site.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open Spend TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp ra : Word}

set_option maxHeartbeats 1000000 in
-- Each error path has a separately decoded return sequence.
/-- Every failed encoding returns the linked table and the exact
converted pointer after restoring the caller's frame. -/
theorem derReject (fault : DerFailure)
    (mapped : Mapped btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding m)
    (ex : TextAccess p btcdRV64CheckSignatureEncodingBase
      btcdRV64CheckSignatureEncoding.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64CheckSignatureEncodingBase + derLink fault, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 = r 10) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64CheckSignatureEncodingBase
        btcdRV64CheckSignatureEncoding.size) := Need.some.mpr ex
  cases fault
  all_goals
    simp only [derLink, derOffset, reduceCtorEq, ↓reduceIte, BitVec.reduceAdd]
    rv_block mapped
    rw [top, saved]
    exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
