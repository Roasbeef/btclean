import BtcLean.Impl.ISA.X86.VerifyItemFindReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingDrop
import BtcLean.Impl.ISA.X86.VerifySavedPairFindDrop

/-!
  # The temporary signature object is released at its real capacity with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * External storage names the same pointer and measured request.
  * Both branches reach +563 with the original deletion count and flags.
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
open Eval.Encoding

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The returned script occupies 32 bytes of scratch already reserved
by the caller, so loading all original code and bindings still works. -/
theorem ItemFindReturn.source
    (h : ItemFindReturn hash signature key ptr address array buffer last s t done out) :
    Source hash out.mem := by
  obtain ⟨_, _, _, built⟩ := h.scan.built
  exact built.pushed.source.after fun a k ext => h.writes a k
    (ext.2.storeField 3592 288 (by decide)) (ext.2.storeField 3928 32 (by decide))

/-- Above the direct limit the buffer pointer and saved capacity
survive the scan and match the real prior allocator response. -/
theorem ItemFindReturn.reserved
    (h : ItemFindReturn hash signature key ptr address array buffer last s t done out)
    (limit : signature.length ≤ 520) (large : 27 < signature.length) :
    Reserved array ptr address signature key out.mem := by
  obtain ⟨_, _, _, built⟩ := h.scan.built
  have info := (built.objects limit).data
  rw [ite_eq_right (not_le.mpr ((Spend.signatureGrowth limit).2 large))] at info
  obtain ⟨_, _, _, _, _, _, _, _, _, short | indirect⟩ := built.path
  · exact False.elim ((not_le.mpr large) short.1)
  obtain ⟨_, _, cap, _, _, ⟨_, _, _, _, request, reply, _⟩, _⟩ := indirect
  refine ⟨_, _, _, request, reply, ?_, ?_⟩
  · rw [h.writes _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), info.2, reply.pointer]
  rw [h.writes _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), cap, request.request.count]

/-- The same measured count in the signature object sends a 1–27
byte signature to the common test and a longer one to free. -/
theorem ItemFindReturn.branch
    (h : ItemFindReturn hash signature key ptr address array buffer last s t done out)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ first, CheckedTrace permissions out first ∧
      first.pc = coreAMD64EvalCheckSigBase + (if signature.length ≤ 27 then 563 else 832) ∧
      first.mem = out.mem ∧ first.fsBase = out.fsBase ∧ first.regs = out.regs := by
  obtain ⟨_, _, _, built⟩ := h.scan.built
  have input := built.objects limit
  let n := (Script.pushEncoding signature).length
  have small : physicalCount n ≤ 784 := by
    have := input.size.2
    unfold physicalCount n
    split <;> omega
  have test : (physicalCount n ≤ 28) = (signature.length ≤ 27) := by
    have : 28 < n ↔ 27 < signature.length := Spend.signatureGrowth limit
    unfold physicalCount
    apply propext
    split <;> omega
  have count : readLE out.mem (helperSP + 108) 4 = word (physicalCount n) := by
    rw [h.writes _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact input.count
  obtain ⟨_, first, steps, pc, tls, mem, kept⟩ :=
    Eval.Encoding.temporary (f := out.flags) (fs := out.fsBase)
      (h.source.checkSigCode size)
      (executable (by decide) (by decide +kernel)) h.result.frame.1 count (readable (by decide))
      small
  rw [← h.result.pc] at steps
  simp only [test] at pc
  exact ⟨first, steps, pc, mem, tls, kept⟩

/-- The branch for the signature's actual length either skips free or
releases its live allocation. The same deletion count reaches +563. -/
theorem ItemFindReturn.drop
    (h : ItemFindReturn hash signature key ptr address array buffer last s t done out)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
