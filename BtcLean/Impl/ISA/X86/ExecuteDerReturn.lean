import BtcLean.Impl.ISA.X86.ExecuteDerBody

/-!
  # x86-64 nil return after successful DERSIG checks

  Checked claims:
  * With the LOW_S bit clear, the measured final conditional
    reaches the second nil return and restores the caller's frame.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open Spend Spend.DerFailure

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {sig : List UInt8}

/-- The post-DERSIG nil epilogue returns through the link saved
by this invocation of the signature checker. -/
theorem derReturn {sp : Word}
    (code : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (off : (!(r 2).getLsbD 7) = true)
    (read : UserSpan p.readable sp 72) (top : r 4 = sp)
    (user : (readLE m (sp + 48) 8).toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64CheckSignatureEncodingBase + 452, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 48) 8 ∧ t.regs 4 = sp + 56 ∧
      t.regs 5 = readLE m (sp + 40) 8 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
        btcdAMD64CheckSignatureEncoding.size) := Need.some.mpr ex
  x86_block code
  rw [ite_eq_left off]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), user,
    rfl, rfl, trivial⟩

end BtcLean.Impl.ISA.X86.Execute
