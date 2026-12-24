import BtcLean.Impl.ISA.X86.VerifyItemFindDrop
import BtcLean.Impl.ISA.X86.VerifyItemEncodingEither
import BtcLean.Impl.ISA.X86.VerifySavedPairEncodingReady

/-!
  # The actual deletion count selects the encoding continuation with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The caller reaches EvalChecksig +648 with the saved flag word.
  * Both live payloads, the reader and the optional backup are preserved.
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

/-- Both deletion outcomes have reached the same entry to the
signature encoding check without modifying the new script code. -/
structure ItemEncodingReady (hash signature key : List UInt8) (ptr address array buffer : Word)
    (last s t done out first : State) : Prop where
  /-- The preceding checked RET provides the count and script. -/
  returned : ItemFindReturn hash signature key ptr address array buffer last s t done out
  /-- The temporary has been retired before testing the count. -/
  path : ∃ z, ReleasePath array ptr address signature key out z ∧ CheckedTrace permissions z first
  /-- The next instructions prepare the signature encoding test. -/
  pc : first.pc = coreAMD64EvalCheckSigBase + 648
  /-- The stack and thread pointers are restored and DF is clear. -/
  frame : first.regs 4 = helperSP ∧ first.fsBase = 0x6000 ∧ first.directionFlag = false
  /-- The released call leaves the direct script code intact. -/
  reads : EncodingReads out.mem first.mem
  /-- The unmodified six registers contain both vector arguments and all flags. -/
  saved : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → first.regs j = last.regs j
  /-- The measured count is unchanged. -/
  count : first.regs 0 = word (Spend.keyHashMatches hash signature).length

/-- Under the consensus flag word the live count from FindAndDelete can take
either branch and reach +648 with the restored vector arguments. -/
theorem ItemFindReturn.ready
    (h : ItemFindReturn hash signature key ptr address array buffer last s t done out)
    (size : hash.length = 20) (limit : signature.length ≤ 520)
    (mask : last.regs 13 = Eval.Consensus.argument flags) :
    ∃ first, ItemEncodingReady hash signature key ptr address array buffer
      last s t done out first := by
  obtain ⟨z, path, pc, top, seg, df, keep, count, saved⟩ := h.drop size limit
  have policy := (saved 13 (by simp)).trans mask
  have image := (keep.source h.source).checkSigCode size
  obtain ⟨_, first, steps, next, tls, mem, regs⟩ :=
    Eval.Consensus.deletionCount (f := z.flags) (fs := z.fsBase) image
      (executable (by decide) (by decide +kernel)) count
      (Spend.keyHashDeletion_count size limit).2 policy
  rw [← pc] at steps
  have trace : CheckedTrace permissions z first := steps
  exact ⟨first, h, ⟨z, path, trace⟩, next,
    ⟨by rw [regs, top], tls.trans seg, trace.direction.trans df⟩,
    by rw [mem]; exact keep, by rw [regs]; exact saved, by rw [regs, count]⟩

/-- The caller still owns the two original vectors in order and their
four-slot allocation after the temporary release. -/
theorem ItemEncodingReady.stack
    (h : ItemEncodingReady hash signature key ptr address array buffer last s t done out first) :
    ItemStack permissions live first.mem sp array 4 [(ptr, signature), (address, key)] := by
  obtain ⟨_, _, _, built⟩ := h.returned.scan.built
  have stack := built.pushed.stack
  have changes : Scan.Framed last.mem first.mem findScratch 368 := by
    intro a n gap
    have child : DisjointRead findScratch 288 a n := gap.storeField 0 288 (by decide)
    exact (h.reads _ _ child (gap.storeField 296 4 (by decide))).trans
      (h.returned.writes _ _ child (gap.storeField 336 32 (by decide)))
  apply stack.after
  · apply stack.header.after
    intro i hi
    exact changes _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findScratch 368 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact changes _ _ (away _ _ (held (by decide)))

/-- The scan and the possible temporary release keep every protected
outer read, including the saved pair and the original reader. -/
theorem ItemEncodingReady.keeps
    (h : ItemEncodingReady hash signature key ptr address array buffer last s t done out first) :
    CheckKeeps last.mem first.mem := by
  apply h.returned.keeps.trans
  exact fun a n _ gap => h.reads a n (gap.storeField 3592 288 (by decide))
    (gap.storeField 3888 4 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
