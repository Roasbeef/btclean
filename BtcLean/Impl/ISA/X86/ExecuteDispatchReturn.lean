import BtcLean.Impl.ISA.X86.ExecuteDispatchLeave

/-!
  # The two verifier epilogues

  Checked claims:
  * The caller regains the saved stack and the ECDSA result
    through the two measured return sites.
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

/-- The actual +269 exit restores the saved BP and returns the
measured result to the caller at +61. -/
theorem dispatchExitBase
    (code : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (read : UserSpan p.readable sp 168) (top : r 4 = sp)
    (ret : readLE m (sp + 160#64) 8 = btcdAMD64SigVerifierVerifyBase + 61) :
    RunToRet (some p) ⟨btcdAMD64BaseSigVerifierVerifyBase + 269, r, f, m, fs⟩
      (fun t => t.pc = btcdAMD64SigVerifierVerifyBase + 61 ∧ t.regs 4 = sp + 168 ∧
        t.regs 5 = readLE m (sp + 152) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
        t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧ t.regs 0 = r 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
        btcdAMD64BaseSigVerifierVerify.size) := Need.some.mpr ex
  x86_block code
  simp only [top, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by rw [ret]; decide, ret, by repeat' constructor⟩

/-- The actual +61 exit restores the saved BP and returns the
measured result to the caller at +2331. -/
theorem dispatchExitOuter
    (code : Mapped btcdAMD64SigVerifierVerifyBase btcdAMD64SigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64SigVerifierVerifyBase btcdAMD64SigVerifierVerify.size)
    (read : UserSpan p.readable sp 32) (top : r 4 = sp)
    (ret : readLE m (sp + 24#64) 8 = btcdAMD64OpcodeCheckSigBase + 2331) :
    RunToRet (some p) ⟨btcdAMD64SigVerifierVerifyBase + 61, r, f, m, fs⟩
      (fun t => t.pc = btcdAMD64OpcodeCheckSigBase + 2331 ∧ t.regs 4 = sp + 32 ∧
        t.regs 5 = readLE m (sp + 16) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
        t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧ t.regs 0 = r 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64SigVerifierVerifyBase
        btcdAMD64SigVerifierVerify.size) := Need.some.mpr ex
  x86_block code
  simp only [top, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by rw [ret]; decide, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
