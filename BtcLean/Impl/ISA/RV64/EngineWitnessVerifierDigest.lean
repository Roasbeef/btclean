import BtcLean.Impl.ISA.RV64.EngineWitnessSingleReturn

/-!
  # The RV64 verifier resumes with a measured digest

  Checked claims:
  * The missing-output return supplies the same verifier fields as an ordinary digest.
  * The saved words and protected reads refer to the memory at the actual signing entry.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV

/-- A signing return at +76 keeps its original caller and the actual digest slice. -/
structure VerifierDigest (u c : State) (msgBytes : List UInt8) : Prop where
  /-- The caller resumes at the first instruction following its digest call. -/
  pc : c.pc = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The caller's stack and goroutine are restored. -/
  caller : c.regs 2 = removalSP ∧ c.regs 27 = 0x6000
  /-- The three return registers describe the allocated array. -/
  slice : c.regs 10 = singlePtr ∧ c.regs 11 = 32 ∧ c.regs 12 = 32
  /-- All 32 bytes are the returned digest. -/
  digest : ShaReply.argument c.mem (c.regs 10) (c.regs 11) = msgBytes
  /-- The earlier immutable inputs survive the whole call. -/
  kept : Core.Heap.Preserved live old 296 u.mem c.mem
  /-- The enclosing caller's link and earlier objects stay live. -/
  upper : SigningUpper u.mem c.mem

/-- The missing-output path returns the exceptional digest and the protected caller. -/
theorem SingleReturned.verifier {u b c : State} (ret : SingleReturned u b c) :
    VerifierDigest u c Sighash.one.bytes :=
  ⟨ret.pc, ret.caller, ret.slice, ret.digest, ret.kept, ret.upper⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
