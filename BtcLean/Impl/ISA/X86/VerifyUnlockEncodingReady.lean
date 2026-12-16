import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingDrop

/-!
  # Reaching the encoding checks with both deletion counts

  The real deletion count and the disabled verification flags
  determine the two conditional jumps. A match still reaches the
  encoding checks because this caller does not require a constant
  script code.

  Checked claims:
  * Either count continues to +648 without writing to the result.
  * The input vector addresses, saved registers and flags survive.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The measured release branch preserves the original loaded
images and resolved import slot for subsequent calls. -/
theorem EncodingReads.source (keep : EncodingReads m heap) (start : Source hash m) :
    Source hash heap :=
  start.after fun a k ext => keep a k (ext.2.storeField 3592 288 (by decide))
    (ext.2.storeField 3888 4 (by decide))

/-- Both deletion outcomes have reached the same entry to the
signature encoding check without modifying the new script code. -/
structure AtEncoding (hash signature key : List UInt8) (ptr address array buffer : Word)
    (v u last s t done out first : State) : Prop where
  /-- The preceding checked RET provides the count and script. -/
  returned : AtFindReturn hash signature key ptr address array buffer v u last s t done out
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

/-- With flags clear the live count from FindAndDelete can take
either branch and reach +648 with the restored vector arguments. -/
theorem AtFindReturn.ready
    (h : AtFindReturn hash signature key ptr address array buffer v u last s t done out)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ first, AtEncoding hash signature key ptr address array buffer
      v u last s t done out first := by
  obtain ⟨z, path, pc, top, seg, df, keep, count, saved⟩ := h.drop size limit
  obtain ⟨_, _, _, built⟩ := h.scan.start.1
  have clear := (saved 13 (by simp)).trans built.pushed.returned.mode.2
  have image := (keep.source h.source).checkSigCode size
  obtain ⟨_, first, steps, next, tls, mem, regs⟩ :=
    deletionCount (f := z.flags) (fs := z.fsBase) image
      (executable (by decide) (by decide +kernel)) count
      (Spend.keyHashDeletion_count size limit).2 clear
  rw [← pc] at steps
  have trace : CheckedTrace permissions z first := steps
  exact ⟨first, h, ⟨z, path, trace⟩, next,
    ⟨by rw [regs, top], tls.trans seg, trace.direction.trans df⟩,
    by rw [mem]; exact keep, by rw [regs]; exact saved, by rw [regs, count]⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
