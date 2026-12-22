import BtcLean.Impl.ISA.X86.ExecuteDerBox

/-!
  # x86-64 DERSIG failure return

  The error constructors have separate continuations. Each loads
  the same interface table and forwards the converted data word.

  Checked claims:
  * The checker restores the original stack and returns the precise
    pair through its saved caller link at every failure site.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open Spend TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {sp ra bp : Word}

set_option maxHeartbeats 1000000 in
-- Each error path has a separately decoded return sequence.
/-- Every failed encoding returns the linked table and the exact
converted pointer after restoring the caller's frame. -/
theorem derReject (fault : DerFailure)
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (read : UserSpan p.readable sp 72) (top : r 4 = sp)
    (saved : readLE m (sp + 40) 8 = bp)
    (address : readLE m (sp + 48) 8 = ra) (user : ra.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64CheckSignatureEncodingBase + derLink fault, r, f, m, fs⟩
        (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 56 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 = r 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
        btcdAMD64CheckSignatureEncoding.size) := Need.some.mpr ex
  have target : (readLE m (sp + 48) 8).toNat < 2 ^ 47 := by rw [address]; exact user
  cases fault
  all_goals
    simp only [derLink, derOffset, BitVec.reduceAdd]
    x86_block mapped
    simp only [top, BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, address, rfl, saved⟩

end BtcLean.Impl.ISA.X86.Execute
