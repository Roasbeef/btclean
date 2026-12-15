import BtcLean.Impl.ISA.RV64.ExecuteRemovalCall

/-!
  # The RV64 base verifier calls the legacy signing function

  Checked claims:
  * The base verifier keeps all three words of the script slice,
    reads the method and engine from the saved receiver and supplies
    the selected input index and transaction pointer.
  * The linked call installs the +76 return address without a store.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {ptr vm : Word}

private theorem unsigned (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 4).truncate 32).zeroExtend 64 := by
  simp only [readLE, Nat.reduceMul]
  bv_decide

/-- After removeSignature returns, the linked call uses the returned
script slice and the three arguments from the actual saved verifier. -/
theorem callLegacyDigest
    (mapped : Mapped btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify m)
    (ex : TextAccess p btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (saved : DataAccess p.readable (r 2 + 168) 8)
    (method : DataAccess p.readable (ptr + 104) 4)
    (engine : DataAccess p.readable ptr 8) (index : DataAccess p.readable (vm + 72) 8)
    (addr : readLE m (r 2 + 168) 8 = ptr) (obj : readLE m ptr 8 = vm) :
    CheckedArrives p ⟨btcdRV64BaseSigVerifierVerifyBase + 54, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase ∧
      t.regs 1 = btcdRV64BaseSigVerifierVerifyBase + 76 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = ((readLE m (ptr + 104) 4).truncate 32).zeroExtend 64 ∧
      t.regs 14 = vm + 8 ∧ t.regs 15 = readLE m (vm + 72) 8) := by
  rv_block mapped
  simp only [addr, obj]
  exact ⟨saved, method, engine, index, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, unsigned _ _, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
