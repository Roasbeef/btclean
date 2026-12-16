import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingResume

/-!
  # The common deletion-count test after the temporary's lifetime

  Only an indirect temporary has a matching allocator and release.
  The live stack registers and the count at the common test are
  the same on both paths.

  Checked claims:
  * Inline storage takes the checked branch without a service call.
  * An indirect push reaches the same test via the installed release.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

/-- The inline branch never frees a buffer. The longer branch calls
the real free stub, obtains its response and resumes the checked path. -/
def ReleasePath (array ptr address : Word) (signature key : List UInt8) (s t : State) : Prop :=
  if signature.length ≤ 27 then CheckedTrace permissions s t
  else ∃ first stub back, CheckedTrace permissions s first ∧
    FreeEntry array ptr address signature key first stub ∧
    signatureFree stub = some back ∧ GetOp.Resumes (fun _ => True) stub back ∧
    CheckedTrace permissions back t

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The branch for the signature's actual length either skips free or
releases its live allocation. The same deletion count reaches +563. -/
theorem AtFindReturn.drop
    (h : AtFindReturn hash signature key ptr address array buffer v u last s t done out)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ z, ReleasePath array ptr address signature key out z ∧
      z.pc = coreAMD64EvalCheckSigBase + 563 ∧
      z.regs 4 = helperSP ∧ z.fsBase = 0x6000 ∧ z.directionFlag = false ∧
      EncodingReads out.mem z.mem ∧
      z.regs 0 = word (Spend.keyHashMatches hash signature).length ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → z.regs j = last.regs j := by
  obtain ⟨first, path, pc, mem, tls, regs⟩ := h.branch size limit
  have rsp : first.regs 4 = helperSP := by rw [regs, h.result.frame.1]
  have ax := h.result.count
  rw [← regs] at ax
  have df := path.direction.trans h.result.frame.2.2
  have saved : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → first.regs j = last.regs j := by
    rw [regs]
    exact h.result.kept
  by_cases short : signature.length ≤ 27
  · rw [ite_eq_left short] at pc
    exact ⟨first, by rw [ReleasePath, ite_eq_left short]; exact path, pc, rsp,
      tls.trans h.result.frame.2.1, df, by rw [mem]; exact fun _ _ _ _ => rfl, ax, saved⟩
  rw [ite_eq_right short] at pc
  have prior : Reserved array ptr address signature key first.mem :=
    mem.symm ▸ h.reserved limit (lt_of_not_ge short)
  have src : Source hash first.mem := mem.symm ▸ h.source
  obtain ⟨stub, request⟩ := Reserved.call (s := first) prior src size pc rsp df
  obtain ⟨back, z, reply, abi, run, next, top, seg, clear, kept, count, preserved⟩ :=
    request.resume src size ax (Spend.keyHashDeletion_count size limit).2
  refine ⟨z, ?_, next, top, seg.trans (tls.trans h.result.frame.2.1), clear, ?_, count,
    fun j hj => (preserved j hj).trans (saved j hj)⟩
  · rw [ReleasePath, ite_eq_right short]
    exact ⟨first, stub, back, path, request, reply, abi, run⟩
  rw [mem] at kept
  exact kept

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
