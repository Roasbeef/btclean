import BtcLean.Impl.ISA.X86.ExecuteConstructorPublish

/-!
  # Return from the x86-64 verifier constructor

  Checked claims:
  * Both linked epilogues pop the saved base pointer and return to
    the original CHECKSIG caller with a nil or forwarded interface.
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

variable {s t u v : State}


/-- Both exits restore the base and stack pointers, using the pushed
link to return to the opcode with the actual interface result. -/
theorem returnConstructor (ok : Bool)
    (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase
      btcdAMD64NewBaseSigVerifier.size)
    (read : UserSpan p.readable sp 696) (top : r 4 = sp)
    (ret : readLE m (sp + 400#64) 8 = btcdAMD64OpcodeCheckSigBase + 2010) :
    RunToRet (some p)
      ⟨btcdAMD64NewBaseSigVerifierBase + (if ok then 494 else 352), r, f, m, fs⟩
      (fun t => t.pc = btcdAMD64OpcodeCheckSigBase + 2010 ∧ t.regs 4 = sp + 408 ∧
        t.regs 5 = readLE m (sp + 392) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
        t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
        t.regs 0 = (if ok then 0 else r 0) ∧ t.regs 3 = (if ok then 0 else r 3)) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64NewBaseSigVerifierBase
        btcdAMD64NewBaseSigVerifier.size) := Need.some.mpr ex
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    x86_block code
    simp only [top, BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      by rw [ret]; decide, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
