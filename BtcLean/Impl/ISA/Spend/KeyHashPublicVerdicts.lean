import BtcLean.Impl.ISA.RV64.EngineWitnessProofFresh
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierLayout
import BtcLean.Impl.ISA.RV64.ExecutePushVerdict
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureMemory
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchFresh
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierLayout
import BtcLean.Impl.ISA.X86.ExecutePositiveReturn
import BtcLean.Impl.ISA.X86.ExecuteFalseReturn
import BtcLean.Impl.ISA.X86.VerifySequencePoolMemory

/-!
  # P2PKH results at the four public interfaces

  The signing paths vary with the hash method. The callers use
  the same return convention on every method. Each path supplies
  its own four final states.

  Checked claims:
  * Both nil tests agree with both Boolean registers and both status slots.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

variable {tx : Tx} {i : Nat} {input : TxIn} {hash : List UInt8} {verdict : Bool}

open RV64.EngineWitness (old live window)

/-- The four caller states expose one verdict. Both Go error
interfaces, both Core status slots, all four return addresses and
the preserved caller data are read from those states. -/
structure PublicVerdicts (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (verdict : Bool) (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State)
    (xc : X86.State) : Prop where
  /-- The RV64 Go return restores the caller and records the final stack depth. -/
  rvGo : RV64.Execute.PushReturned live
    (RV64.EngineWitness.KeyHash.verifierMemory tx.body i input input.scriptSig.code.val hash)
    old (window 0) 0x5000 0x6000 0 verdict rv
  /-- The x86-64 Go return preserves the caller on either result. -/
  xGo :
    let m := X86.EngineWitness.KeyHash.verifierMemory tx.body i input input.scriptSig.code.val hash
    if verdict then X86.Execute.Accepted live m old 0 (window 0) 0x7318 0x5000 0x6000 true x
    else X86.Execute.Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false x
  /-- Success retains the true byte in both Go memories. -/
  accepted : verdict = true → rv.mem RV64.EngineWitness.KeyHash.acceptedPtr = 1 ∧
    x.mem X86.EngineWitness.KeyHash.acceptedPtr = 1
  /-- Control returns to each caller. -/
  pc : rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000
  /-- Both Core returns restore the saved registers and x86-64 keeps its TLS base. -/
  restored : RV64.GetOp.Restored RV64.VerifySequenceFixture.regs rc.regs ∧
    xc.fsBase = 0x6000 ∧ X86.GetOp.Restored X86.Verify.SequencePool.registers xc.regs
  /-- Both Go nil tests and both Core success tests give the same Boolean. -/
  values : (rv.regs 10 == 0) = verdict ∧ (x.regs 0 == 0) = verdict ∧
    (rc.regs 10 == 1) = verdict ∧ (xc.regs 0 == 1) = verdict
  /-- Each Core result register contains exactly zero or one. -/
  bits : rc.regs 10 = (if verdict then 1 else 0) ∧ xc.regs 0 = rc.regs 10
  /-- Each Core status word contains zero on success and two on failure. -/
  status : (Btcd.RiscV.readLE rc.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2) ∧
    (Btcd.RiscV.readLE xc.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 =
      (if verdict then 0 else 2)

/-- The return clauses of the four public paths imply the same
Boolean at all four interfaces, with their exact result encodings. -/
theorem PublicVerdicts.ofReturns {rv rc : Btcd.RiscV.State} {x xc : X86.State}
    (retR : RV64.Execute.PushReturned live
      (RV64.EngineWitness.KeyHash.verifierMemory tx.body i input input.scriptSig.code.val hash)
      old (window 0) 0x5000 0x6000 0 verdict rv)
    (retX :
      let m := X86.EngineWitness.KeyHash.verifierMemory tx.body i input
        input.scriptSig.code.val hash
      if verdict then X86.Execute.Accepted live m old 0 (window 0) 0x7318 0x5000 0x6000 true x
      else X86.Execute.Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false x)
    (nilX : (x.regs 0 == 0) = verdict)
    (heldR : verdict = true → rv.mem RV64.EngineWitness.KeyHash.acceptedPtr = 1)
    (heldX : verdict = true → x.mem X86.EngineWitness.KeyHash.acceptedPtr = 1)
    (coreR : rc.pc = 0x6200 ∧ RV64.GetOp.Restored RV64.VerifySequenceFixture.regs rc.regs ∧
      rc.regs 10 = (if verdict then 1 else 0) ∧
      (Btcd.RiscV.readLE rc.mem 0x4000 4).truncate 32 = (if verdict then 0 else 2))
    (pc : xc.pc = 0x5000)
    (kept : xc.fsBase = 0x6000 ∧ X86.GetOp.Restored X86.Verify.SequencePool.registers xc.regs)
    (bit : xc.regs 0 = (if verdict then 1 else 0))
    (error : (Btcd.RiscV.readLE xc.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 =
      (if verdict then 0 else 2)) :
    PublicVerdicts tx i input hash verdict rv x rc xc := by
  obtain ⟨pcR, keptR, bitR, errorR⟩ := coreR
  have pcX : x.pc = 0x5000 := by cases verdict <;> exact retX.1
  refine ⟨retR, retX, fun ok => ⟨heldR ok, heldX ok⟩, ⟨retR.1, pcX, pcR, pc⟩,
    ⟨keptR, kept⟩, ⟨retR.2.2.2.2.2.2, nilX, ?_⟩, ⟨bitR, bit.trans bitR.symm⟩, errorR, error⟩
  rw [bitR, bit]
  cases verdict <;> decide

end BtcLean.Impl.ISA.Spend.KeyHashFixture
