import BtcLean.Impl.ISA.RV64.EngineWitnessDerBranch

/-!
  # The RV64 caller frame at a DER failure block

  The same error continuation can consume a checked trace regardless
  of how the caller derived its selected fault.

  Checked claims:
  * Both the measured PC and the frame used for error construction
    come from the original checked signature invocation.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

/-- The selected malformed branch retains the caller's stack, thread
and both spills, ready to construct its concrete txscript error. -/
structure DerErrorEntry (u z : State) (fault : DerFailure) : Prop where
  /-- The entire checked prefix starts at the signature method call. -/
  trace : CheckedTrace permissions u z
  /-- Each branch begins with the instruction that stores its own error. -/
  pc : z.pc = btcdRV64CheckSignatureEncodingBase + derOffset (some fault)
  /-- The checker owns the frame it reserved at entry. -/
  stack : z.regs 2 = policySP
  /-- The two concrete spills are the only writes so far. -/
  spills : z.mem = policySpills u.mem policySP (u.regs 1) (u.regs 11)
  /-- The thread and its reserved registers survive the branch. -/
  thread : z.regs 27 = 0x6000

/-- The selected DER failure reaches its constructor through the exact
checked prefix, leaving the stack and two spills intact. -/
theorem DerBranch.errorEntry {fault : DerFailure}
    (run : DerBranch m flags i signature method t u v z)
    (bad : DerFailure.classify signature.data = some fault) :
    DerErrorEntry u z fault := by
  obtain ⟨pc, top, thread, _, mem⟩ := run.result
  rw [bad] at pc
  exact ⟨run.length.trace.trans run.trace, pc, top.trans run.length.stack.1,
    mem.trans run.length.spills, thread.trans run.length.stack.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
