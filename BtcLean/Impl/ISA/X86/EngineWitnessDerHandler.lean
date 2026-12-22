import BtcLean.Impl.ISA.X86.EngineWitnessDerPreserved
import BtcLean.Impl.ISA.X86.ExecuteDerLeave

/-!
  # The x86-64 typed CHECKSIG return

  The saved return address and script error refer to the same CHECKSIG
  invocation. The checked handler returns the source box. The target
  assigned by the classifier is still available, off the return path.

  Checked claims:
  * The positive type check takes the checked return to dispatchOpcode.
  * Both error words, the original caller and all three fields survive.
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

open TokenizerImages

variable {fault : DerFailure} {d q r c p e y result : State} {scratch temp : Memory}
  {sig h : List UInt8}

/-- The handler's early return restores the original dispatcher, carrying
the exact error and the converted object from the failed signature gate. -/
structure DerHandler (fault : DerFailure) (a p y : State) : Prop where
  /-- The caller regains control by a checked RET. -/
  path : Returns permissions p (· = y)
  /-- The dispatcher resumes at the link saved by its own CALL. -/
  pc : y.pc = btcdAMD64DispatchOpcodeBase + 2543
  /-- The restored stack and base pointer belong to the original call. -/
  top : y.regs 4 = child old + (-64) ∧ y.regs 5 = a.regs 5
  /-- The thread, TLS and Go zero vector retain the caller values. -/
  abi : y.regs 14 = 0x6000 ∧ y.fsBase = a.fsBase ∧ y.regs 46 = 0 ∧ y.regs 47 = 0
  /-- Both returned interface words identify the original boxed error. -/
  pair : y.regs 0 = btcdAMD64ErrorITabBase ∧ y.regs 3 = window 5
  /-- The real return does not write memory. -/
  memory : y.mem = p.mem
  /-- The original code, message pointer and message length remain readable. -/
  fields : ErrorAt y.mem (window 5) (word fault.code) fault.message.2.1 fault.message.2.2
  /-- The higher caller can still read the original saved slots. -/
  higher : EqualKept a.mem y.mem

/-- CHECKSIG returns the original error through its checked early epilogue
for every scratch state admitted by the allocation and assignment. -/
theorem DerAnswer.leave (answer : DerAnswer temp c p)
    (site : DerClassify fault v c) (fresh : FreshIssue scratch r v)
    (issue : DerIssue fault q r) (copied : DerCopied m fault signature a d q) :
    ∃ y, DerHandler fault a p y := by
  have code := site.code.after answer.kept
  obtain ⟨tag, ptr, bp, link⟩ := answer.reload site fresh issue copied
  obtain ⟨before, y, path, ret, step, pc, stack, saved, g, fs, lo, hi, mem, tab, obj⟩ :=
    leaveDerError (f := p.flags) (fs := p.fsBase) code.handler.1 code.handler.2.1
      (readable (by decide)) answer.site.2.1 answer.site.2.2.2 bp link
  rw [← answer.site.1] at path
  obtain ⟨_, _, _, _, tls, low, high, _⟩ := fresh.caller
  refine ⟨y, ⟨before, y, path, ret, step, rfl⟩, pc, ⟨stack, saved⟩,
    ⟨g.trans answer.site.2.2.1, ?_, ?_, ?_⟩, ⟨tab.trans tag, obj.trans ptr⟩,
    mem, mem.symm ▸ (answer.fields site).1, mem.symm ▸ answer.higher site fresh issue copied⟩
  · rw [fs, answer.abi.2.1, site.abi.2.1, tls, issue.route.stack.2.2.2.1, copied.tls]
  · rw [lo, answer.abi.2.2.1, site.abi.2.2.1, low, issue.route.stack.2.2.2.2.1]
  rw [hi, answer.abi.2.2.2, site.abi.2.2.2, high, issue.route.stack.2.2.2.2.2]

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
