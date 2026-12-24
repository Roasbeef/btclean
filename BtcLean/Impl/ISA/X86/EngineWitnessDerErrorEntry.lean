import BtcLean.Impl.ISA.X86.EngineWitnessEncodingReturnFrame
import BtcLean.Impl.ISA.X86.EngineWitnessDerBranch

/-!
  # The x86-64 caller frame at a DER failure block

  The same error continuation can consume a checked trace regardless
  of how the caller derived its selected fault.

  Checked claims:
  * Both the measured PC and the frame used for error construction
    come from the original checked signature invocation.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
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
  pc : z.pc = btcdAMD64CheckSignatureEncodingBase + derOffset (some fault)
  /-- The checker owns the frame it reserved at entry. -/
  stack : z.regs 4 = valueFrame ∧ z.regs 5 = valueFrame + 40
  /-- The two concrete spills are the only writes so far. -/
  spills : z.mem = encodingWrites u.mem valueFrame u.regs
  /-- The thread and its reserved registers survive the branch. -/
  thread : z.regs 14 = u.regs 14 ∧ z.fsBase = u.fsBase ∧
    z.regs 46 = u.regs 46 ∧ z.regs 47 = u.regs 47

/-- The saved encoding frame and the measured DER branch supply the error
entry for the field selected by the independent classifier. -/
theorem DerBranch.errorEntryWithFrame {fault : DerFailure}
    (run : DerBranch m flags i signature method t u v z)
    (entry : EncodingReturnFrame m t u method)
    (bad : DerFailure.classify signature.data = some fault) :
    DerErrorEntry u z fault := by
  obtain ⟨pc, top, bp, g, fs, lo, hi, _, mem⟩ := run.result
  rw [bad] at pc
  obtain ⟨thread, base, b, c⟩ := run.length.thread
  exact ⟨run.length.trace.trans run.trace, pc, ⟨top.trans run.length.stack.1,
    bp.trans run.length.stack.2⟩, mem.trans run.length.spills,
    g.trans (thread.trans entry.state.g.symm), fs.trans base, lo.trans b, hi.trans c⟩

/-- The selected DER failure reaches its constructor through the exact
checked prefix, leaving the stack and two spills intact. -/
theorem DerBranch.errorEntry {fault : DerFailure}
    (run : DerBranch m flags i signature method t u v z)
    (entry : EncodingRequest m flags i signature key t u method)
    (bad : DerFailure.classify signature.data = some fault) :
    DerErrorEntry u z fault := by
  exact run.errorEntryWithFrame entry.returnFrame bad

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
