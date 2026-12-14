import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigLoop

/-!
  # The base verifier call site in RV64 opcodeCheckSig

  Checked claims:
  * A nil witness program selects the second loop at +1656.
  * The actual link and argument registers identify newBaseSigVerifier.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra vm g : Word} {s t : State}

/-- With the witness program absent, the first cleared object
leads to the second clear loop for the base verifier. -/
theorem nextVerifier (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (engine : r 16 = vm) (top : r 2 = sp)
    (access : DataAccess p.readable (vm + 392) 8) (program : readLE m (vm + 392) 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 386, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 1656 ∧ SignatureRegs r t.regs ∧
      t.regs 5 = sp + 736 ∧ t.regs 6 = sp + 992 ∧ t.mem = m) := by
  rv_block mapped
  rw [engine]
  refine ⟨access, ?_⟩
  rw [program, ite_eq_left (by decide)]
  rv_block mapped 1656
  rw [top]
  exact ⟨_, .refl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The linked constructor receives the key from the three saved words,
the signature from the returning registers and the original engine. -/
theorem callBaseVerifier (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (top : r 2 = sp) (read : Span p.readable sp 1056) (aligned : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 1712, r, m⟩ (fun t =>
      t.pc = btcdRV64NewBaseSigVerifierBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigBase + 1728 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 16 = r 16 ∧
      t.regs 10 = readLE m (sp + 424) 8 ∧ t.regs 11 = readLE m (sp + 368) 8 ∧
      t.regs 12 = readLE m (sp + 400) 8 ∧
      t.regs 13 = r 10 ∧ t.regs 14 = r 11 ∧ t.regs 15 = r 12 ∧ t.mem = m) := by
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
