import BtcLean.Impl.ISA.X86.VerifySavedPairEncodingReady
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReads

/-!
  # The real execution supplies the signature checker and error frame

  The checked scan writes the direct count of either a four-byte
  or 25-byte script. It cannot overwrite the return link, guard,
  original interpreter frame pointer or the empty alternate stack.

  Checked claims:
  * The signature encoding call uses the actual vectors, flags and status.
  * Its strict predicate and the original interpreter text are loaded.
  * The caller supplies every saved slot needed by a DER error return.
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

variable {call builder fin checked origin : State}

/-- The strict encoding predicate is mapped in the same original
image as the signature and public-key checks. -/
theorem strictText (src : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64IsValidSignatureEncodingBase coreAMD64IsValidSignatureEncoding m := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  exact src.loaded (RV64.EngineWitness.Segment.mappedWith
    (i := imageIndex coreAMD64IsValidSignatureEncodingBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)

/-- The original flagged caller, measured stack and image supply the
actual encoding request and the address of the public-key operand. -/
theorem EncodingReady.input
    (h : EncodingReady hash signature key ptr address array buffer last s t done out first)
    (size : hash.length = 20) (limit : signature.length ≤ 520)
    (mask : last.regs 13 = Eval.Consensus.argument flags) :
    EncodingInput flags signature key array ptr address first ∧
      first.regs 12 = array + 24 ∧ Source hash first.mem := by
  obtain ⟨_, _, _, b⟩ := h.returned.scan.built
  have src := h.reads.source h.returned.source
  have vectors := b.pushed.returned.vectors
  exact ⟨⟨h.pc, h.frame, (h.saved 5 (by decide)).trans vectors.1,
    (h.saved 13 (by decide)).trans mask, (h.saved 14 (by decide)).trans
      b.pushed.returned.outputs.1, h.stack, limit, src.checkSigCode size,
    (src.encoding size).1, strictText src size⟩,
    (h.saved 12 (by decide)).trans vectors.2, src⟩

/-- The size written by deletion and the saved registers in the
original invocation determine all fields used by DER cleanup. -/
theorem EncodingReady.errorFrame
    (h : EncodingReady hash signature key ptr address array buffer last s t done out first)
    (inv : SigInvocation flags hash signature key ptr address origin checked entry call)
    (b : BuiltPush hash signature key ptr address array buffer call builder fin last)
    (caller : CheckCaller flags signature key origin first.mem)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    EncodingFrame first.mem := by
  have keep (a : Word) (n : Nat) (below : DisjointRead findScratch 288 a n)
      (status : DisjointRead (helperSP + 8) 4 a n)
      (script : DisjointRead scriptCode 32 a n) : readLE first.mem a n = readLE last.mem a n :=
    (h.reads a n below status).trans (h.returned.writes a n below script)
  refine ⟨⟨(findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)).length,
    ?_, ?_⟩, ?_, ?_, ?_, caller.2.2⟩
  · rw [h.reads]
    · exact h.returned.count
    all_goals exact separate (by decide) (by decide) (by decide)
  · rw [Spend.keyHashDeletion_length size limit]
    omega
  · rw [keep, keep (0x6000 + 40) 8]
    · exact b.pushed.guard
    all_goals exact separate (by decide) (by decide) (by decide)
  · rw [keep]
    · exact b.pushed.saved.2.1.trans inv.frame.1
    all_goals exact separate (by decide) (by decide) (by decide)
  rw [keep]
  · exact b.pushed.link
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
