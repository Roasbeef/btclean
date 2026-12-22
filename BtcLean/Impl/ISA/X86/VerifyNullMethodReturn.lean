import BtcLean.Impl.ISA.X86.VerifyNullMethodDecision

/-!
  # The actual x86-64 method return after checking the null signature

  Checked claims:
  * Both key-shape cases restore the original stack, thread and callee-saved registers.
  * RAX is zero at offset 716 and the enclosing success byte remains one.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back prev ip : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- A false verdict returns through the link from the original
indirect call, restoring the live registers and the caller's stack. -/
structure NullMethodReturned (entry back : State) : Prop where
  /-- The reached false branch precedes the checked epilogue and RET. -/
  path : ∃ z, NullMethodDecision entry z ∧ Returns permissions z (· = back)
  /-- The return address and RAX belong to the checker invocation. -/
  result : back.pc = coreAMD64EvalCheckSigBase + 716 ∧ back.regs 0 = 0
  /-- The thread, stack and direction flag are restored. -/
  frame : back.regs 4 = helperSP ∧ back.fsBase = 0x6000 ∧ back.directionFlag = false
  /-- The six saved registers have their original values. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → back.regs j = entry.regs j
  /-- The enclosing helper's success byte is still one. -/
  helper : readLE back.mem (helperSP + 8) 1 = 1
  /-- The callee wrote only to its own stack frame. -/
  reads : Scan.Framed entry.mem back.mem checkerSP 216

/-- All nonempty keys through the 520-byte limit give a finite false
return to the actual caller for an empty signature. -/
theorem NullMethod.returnFalse
    (gate : NullMethod flags hash key array last out result entry)
    (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ back, NullMethodReturned entry back := by
  obtain ⟨z, h⟩ := gate.decideEmpty pos limit
  have ex := executable (a := coreAMD64CheckECDSASignatureBase)
    (n := coreAMD64CheckECDSASignature.size) (by decide) (by decide +kernel)
  have same := h.writes
  unfold Scan.Framed at same
  have link : readLE z.mem (checkerSP + 216) 8 = coreAMD64EvalCheckSigBase + 716 :=
    (same _ _ (separate (by decide) (by decide) (by decide))).trans gate.call.savedWords.1
  have guard : readLE z.mem (checkerSP + 152#64) 8 = readLE z.mem (0x6000 + 40) 8 := by
    rw [same _ _ (separate (by decide) (by decide) (by decide)),
      same _ _ (separate (by decide) (by decide) (by decide))]
    exact gate.call.savedWords.2.2
  obtain ⟨before, back, steps, decoded, ret, site, frame, fs, rsp, value, bx,
    a, b, c, d, fp, _⟩ :=
    Eval.Checker.finish (fs := z.fsBase) (f := z.flags)
      (Eval.preserve h.trace gate.mapped.2.2.2 ex) ex h.frame.2 (readable (by decide))
      (by rw [h.frame.1]; exact readable (by decide)) (by rw [h.frame.1]; exact guard)
      (by rw [link]; decide)
  rw [← h.pc] at steps
  have all : CheckedTrace permissions entry back := h.trace.trans (steps.tail ret)
  refine ⟨back, ⟨z, h, before, back, steps, decoded, ret, rfl⟩,
    ⟨site.trans link, value.trans h.zero⟩,
    ⟨rsp, fs.trans h.frame.1, all.direction.trans gate.call.frame.2.2⟩, ?_, ?_, ?_⟩
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [same] at bx fp a b c d
    obtain ⟨r3, r12, r13, r14, r15, r5⟩ := checkerSaved entry
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bx.trans r3
    · exact fp.trans r5
    · exact a.trans r12
    · exact b.trans r13
    · exact c.trans r14
    · exact d.trans r15
  · rw [frame, same _ _ (separate (by decide) (by decide) (by decide))]
    exact gate.call.savedWords.2.1
  rw [frame]
  exact fun a n gap => (same a n (gap.storeField 0 152 (by decide))).trans
    (checkerGuardFrame entry a n gap)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
