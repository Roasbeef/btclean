import BtcLean.Impl.ISA.X86.EngineWitnessDispatchGrant
import BtcLean.Impl.ISA.X86.ExecuteDispatchReturn

/-!
  # Four linked caller returns

  Checked claims:
  * The two checker exits and the two verifier exits each
    use the saved BP and actual linked return word.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


/-- A local epilogue consumes a specific saved BP and a checked RET.
All four of these epilogues keep AX unchanged. -/
structure DispatchExit (s t : State) (pc sp bp : Word) : Prop where
  /-- The last instruction is a checked RET. -/
  path : Returns permissions s (· = t)
  /-- The popped link is the caller's continuation. -/
  target : t.pc = pc
  /-- The incoming stack pointer is restored. -/
  top : t.regs 4 = sp
  /-- The actual saved BP is restored. -/
  saved : t.regs 5 = bp
  /-- The thread and zero vector remain intact. -/
  abi : t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
    t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47
  /-- The exit changes no memory. -/
  mem : t.mem = s.mem
  /-- The Boolean register is unchanged. -/
  value : t.regs 0 = s.regs 0

variable {bp : Word}

/-- The +113 exit uses its actual caller link and saved BP. -/
theorem DispatchExit.restoreKind
    (image : Loaded live old s.mem btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck
      (UserSpan permissions.executable btcdAMD64VerifySigCheckBase
        btcdAMD64VerifySigCheck.size))
    (pc : s.pc = btcdAMD64VerifySigCheckBase + 113)
    (top : s.regs 4 = ecdsaSP + 8)
    (saved : readLE s.mem (ecdsaSP + 8 + 72) 8 = bp)
    (ret : readLE s.mem (ecdsaSP + 8 + 80) 8 = btcdAMD64CheckSignatureBase + 38) :
    ∃ t, DispatchExit s t (btcdAMD64CheckSignatureBase + 38) (selectorSP + 8) bp := by
  obtain ⟨before, t, path, fetch, step, target, stack, base, g, fs, lo, hi, mem, value⟩ :=
    dispatchExitKind (f := s.flags) (fs := s.fsBase) image.1 image.2.1
      (readable (by decide)) top ret
  rw [← pc] at path
  exact ⟨t, ⟨before, t, path, fetch, step, rfl⟩, target, stack, base.trans saved,
    ⟨g, fs, lo, hi⟩, mem, value⟩

/-- The +38 exit uses its actual caller link and saved BP. -/
theorem DispatchExit.restoreCache
    (image : Loaded live old s.mem btcdAMD64CheckSignatureBase btcdAMD64CheckSignature
      (UserSpan permissions.executable btcdAMD64CheckSignatureBase
        btcdAMD64CheckSignature.size))
    (pc : s.pc = btcdAMD64CheckSignatureBase + 38)
    (top : s.regs 4 = selectorSP + 8)
    (saved : readLE s.mem (selectorSP + 8 + 16) 8 = bp)
    (ret : readLE s.mem (selectorSP + 8 + 24) 8 = btcdAMD64BaseSigVerifierVerifyBase + 269) :
    ∃ t, DispatchExit s t (btcdAMD64BaseSigVerifierVerifyBase + 269) (removalSP + 8) bp := by
  obtain ⟨before, t, path, fetch, step, target, stack, base, g, fs, lo, hi, mem, value⟩ :=
    dispatchExitCache (f := s.flags) (fs := s.fsBase) image.1 image.2.1
      (readable (by decide)) top ret
  rw [← pc] at path
  exact ⟨t, ⟨before, t, path, fetch, step, rfl⟩, target, stack, base.trans saved,
    ⟨g, fs, lo, hi⟩, mem, value⟩

/-- The +269 exit uses its actual caller link and saved BP. -/
theorem DispatchExit.restoreBase
    (image : Loaded live old s.mem btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify
      (UserSpan permissions.executable btcdAMD64BaseSigVerifierVerifyBase
        btcdAMD64BaseSigVerifierVerify.size))
    (pc : s.pc = btcdAMD64BaseSigVerifierVerifyBase + 269)
    (top : s.regs 4 = removalSP + 8)
    (saved : readLE s.mem (removalSP + 8 + 152) 8 = bp)
    (ret : readLE s.mem (removalSP + 8 + 160) 8 = btcdAMD64SigVerifierVerifyBase + 61) :
    ∃ t, DispatchExit s t (btcdAMD64SigVerifierVerifyBase + 61) (methodSP + 8) bp := by
  obtain ⟨before, t, path, fetch, step, target, stack, base, g, fs, lo, hi, mem, value⟩ :=
    dispatchExitBase (f := s.flags) (fs := s.fsBase) image.1 image.2.1
      (readable (by decide)) top ret
  rw [← pc] at path
  exact ⟨t, ⟨before, t, path, fetch, step, rfl⟩, target, stack, base.trans saved,
    ⟨g, fs, lo, hi⟩, mem, value⟩

/-- The +61 exit uses its actual caller link and saved BP. -/
theorem DispatchExit.restoreOuter
    (image : Loaded live old s.mem btcdAMD64SigVerifierVerifyBase btcdAMD64SigVerifierVerify
      (UserSpan permissions.executable btcdAMD64SigVerifierVerifyBase
        btcdAMD64SigVerifierVerify.size))
    (pc : s.pc = btcdAMD64SigVerifierVerifyBase + 61)
    (top : s.regs 4 = methodSP + 8)
    (saved : readLE s.mem (methodSP + 8 + 16) 8 = bp)
    (ret : readLE s.mem (methodSP + 8 + 24) 8 = btcdAMD64OpcodeCheckSigBase + 2331) :
    ∃ t, DispatchExit s t (btcdAMD64OpcodeCheckSigBase + 2331) (issueSP + 8) bp := by
  obtain ⟨before, t, path, fetch, step, target, stack, base, g, fs, lo, hi, mem, value⟩ :=
    dispatchExitOuter (f := s.flags) (fs := s.fsBase) image.1 image.2.1
      (readable (by decide)) top ret
  rw [← pc] at path
  exact ⟨t, ⟨before, t, path, fetch, step, rfl⟩, target, stack, base.trans saved,
    ⟨g, fs, lo, hi⟩, mem, value⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
