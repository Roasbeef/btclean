import BtcLean.Impl.ISA.X86.VerifySavedPairMethodReturnSpills
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodReturnOutput

/-!
  # Returning the verifier Boolean to the locking interpreter

  Use the helper guard and the saved nonvolatile register values
  from the same OP_CHECKSIG that reached the verifier.

  Checked claims:
  * The original interpreter resumes at +13704 with its Boolean slot.
  * The live stack still owns both operands and the caller retains its flags.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The original helper link resumes the interpreter with success,
the actual result byte and both operands still on the stack. -/
structure VerifiedExit (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u z done : State) (ok : Bool) : Prop where
  /-- The signature check and subsequent helper RET are consecutive. -/
  path : ∃ back,
    ReturnedMethod flags hash signature key ptr address origin target u z back ok ∧
    Returns permissions back (· = done)
  /-- The active array is the measured four-element allocation. -/
  slots : array = Core.SequencePool.headers 4
  /-- The helper restores the actual caller registers and protected locals. -/
  preserved : ∃ prev checked ip invoke,
    Matched flags signature key (Core.SequencePool.headers 4) ptr address origin target
      prev checked ∧
    SigInvocation flags hash signature key ptr address origin checked ip invoke ∧
    CheckerReadsAfter (some (AfterVerification signature key ptr address))
      ip.mem done.mem true ∧
    ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → done.regs j = invoke.regs j
  /-- The helper returned through the link pushed by the opcode. -/
  pc : done.pc = coreAMD64EvalScriptBase + 13704
  /-- The helper reports success and the output byte holds the result. -/
  result : done.regs 0 = 1 ∧ readLE done.mem (sp + 178) 1 = (if ok then 1 else 0)
  /-- The caller still needs to discard its four stack arguments. -/
  frame : done.regs 4 = sp - 32 ∧ done.fsBase = 0x6000 ∧ done.directionFlag = false ∧
    done.regs 5 = sp + 1840 ∧ done.regs 12 = registers 6
  /-- The caller retains its live input vectors. -/
  stack : MainStack permissions live done.mem sp array 4 [(ptr, signature), (address, key)]
  /-- Both original return frames remain available. -/
  caller : CheckCaller flags signature key origin done.mem
  /-- The linked text and external data are still loaded. -/
  source : Source hash done.mem true

/-- The measured signature check returns to EvalScript +13704
with the returned Boolean in its original slot and success in RAX. -/
theorem ReturnedMethod.leave
    (h : ReturnedMethod flags hash signature key ptr address origin target u z back ok)
    (size : hash.length = 20) :
    ∃ done, VerifiedExit flags hash signature key ptr address (Core.SequencePool.headers 4)
      origin target u z done ok := by
  obtain ⟨prev, checked, ip, s, pass, old, saved, guard, link, reads⟩ := h.spills
  obtain ⟨t, trace, pc, mem, tls, top, one⟩ := h.output size
  obtain ⟨restored, same, pushed⟩ := checkerOutputSaved saved guard link ok
  obtain ⟨code, outer, stored, byte⟩ := h.stored
  rw [← mem] at restored same pushed code outer stored byte
  have ex : UserSpan permissions.executable coreAMD64EvalCheckSigBase
      coreAMD64EvalCheckSig.size := executable (by decide) (by decide +kernel)
  obtain ⟨before, done, steps, decoded, ret, next, keep, seg, rsp, ax, bx, bp, a, b, c, d, _⟩ :=
    Eval.Checker.leave (f := t.flags) (fs := t.fsBase) (code.checkSigCode size) ex top
      (readable (by decide)) (by rw [tls]; exact readable (by decide))
      (by rw [tls]; exact same) (by rw [pushed]; decide)
  rw [← pc] at steps
  have suffixPath : CheckedTrace permissions t done := steps.tail ret
  have kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → done.regs j = s.regs j := by
    obtain ⟨r3, r5, r12, r13, r14, r15⟩ := restored
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bx.trans r3
    · exact bp.trans r5
    · exact a.trans r12
    · exact b.trans r13
    · exact c.trans r14
    · exact d.trans r15
  refine ⟨done, ⟨back, h, before, done, trace.trans steps, decoded, ret, rfl⟩,
    rfl, ⟨prev, checked, ip, s, pass, old, ?_, kept⟩, next.trans pushed,
    ⟨ax.trans one, by rw [keep]; exact byte⟩,
    ⟨rsp, seg.trans tls, suffixPath.direction.trans (trace.direction.trans h.frame.2.2),
      (kept 5 (by decide)).trans old.frame.1, (kept 12 (by decide)).trans old.frame.2⟩,
    keep.symm ▸ stored, keep.symm ▸ outer, keep.symm ▸ code⟩
  rw [keep, mem]
  exact reads.output ok

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
