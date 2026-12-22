import BtcLean.Impl.ISA.X86.VerifySavedPairMethodOutput

/-!
  # Returning a negative CHECKSIG result to the interpreter

  A malformed key makes the checker return false. The helper
  writes that Boolean, checks its guard and returns true to the
  interpreter. The interpreter must consume the two inputs next.

  Checked claims:
  * The interpreter resumes at +13704 with the original registers.
  * The result byte is zero and both active payloads remain live.
  * The original verifier frames and optional backup survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

open Eval.InlineInsert
variable {ip prev invoke : State}

/-- The original helper link resumes the interpreter with success,
a false result byte and both operands still on the stack. -/
structure MethodExit (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address array : Word) (origin target u done : State) : Prop where
  /-- The method rejection and subsequent helper RET are consecutive. -/
  path : ∃ entry back, BadMethod flags hash signature key ptr address origin target u entry back ∧
    Returns permissions back (· = done)
  /-- The active array is the measured four-element allocation. -/
  slots : array = Core.SequencePool.headers 4
  /-- The helper restores the actual caller registers and protected locals. -/
  preserved : ∃ prev checked ip invoke,
    Matched flags signature key (Core.SequencePool.headers 4) ptr address origin target
      prev checked ∧
    SigInvocation flags hash signature key ptr address origin checked ip invoke ∧
    CheckerReads ip.mem done.mem ∧
    ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → done.regs j = invoke.regs j
  /-- The helper returned through the link pushed by the opcode. -/
  pc : done.pc = coreAMD64EvalScriptBase + 13704
  /-- The helper reports success and the output byte holds the result. -/
  result : done.regs 0 = 1 ∧ readLE done.mem (sp + 178) 1 = 0
  /-- The caller still needs to discard its four stack arguments. -/
  frame : done.regs 4 = sp - 32 ∧ done.fsBase = 0x6000 ∧ done.directionFlag = false ∧
    done.regs 5 = sp + 1840 ∧ done.regs 12 = registers 6
  /-- The caller retains its live input vectors. -/
  stack : MainStack permissions live done.mem sp array 4 [(ptr, signature), (address, key)]
  /-- Both original return frames remain available. -/
  caller : CheckCaller flags signature key origin done.mem
  /-- The linked text and external data are still loaded. -/
  source : Source hash done.mem

/-- The measured method rejection returns to EvalScript +13704
with the false byte in its original slot and success in RAX. -/
theorem BadMethod.leave
    (h : BadMethod flags hash signature key ptr address origin target u entry back)
    (size : hash.length = 20) :
    ∃ done, MethodExit flags hash signature key ptr address (Core.SequencePool.headers 4)
      origin target u done := by
  obtain ⟨prev, checked, ip, s, pass, old, saved, guard, link, reads⟩ := h.spills
  have reached := h
  obtain ⟨_, ⟨_, _, _, _, gate, _⟩, reject, _, caller⟩ := reached
  obtain ⟨t, trace, pc, mem, tls, top, one⟩ := reject.output gate size
  obtain ⟨restored, same, pushed⟩ := checkerOutputSaved saved guard link false
  simp only [Bool.false_eq_true, ↓reduceIte] at restored same pushed
  obtain ⟨code, outer, stored, zero⟩ := reject.stored caller
  rw [← mem] at restored same pushed code outer stored zero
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
  refine ⟨done, ⟨entry, back, h, before, done, trace.trans steps, decoded, ret, rfl⟩,
    rfl, ⟨prev, checked, ip, s, pass, old, ?_, kept⟩, next.trans pushed,
    ⟨ax.trans one, by rw [keep]; exact zero⟩,
    ⟨rsp, seg.trans tls, suffixPath.direction.trans (trace.direction.trans reject.frame.2.2),
      (kept 5 (by decide)).trans old.frame.1, (kept 12 (by decide)).trans old.frame.2⟩,
    keep.symm ▸ stored, keep.symm ▸ outer, keep.symm ▸ code⟩
  rw [keep, mem]
  exact fun a k gap buf endPtr slot => (slot.read_store ..).trans (reads a k gap buf endPtr slot)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
