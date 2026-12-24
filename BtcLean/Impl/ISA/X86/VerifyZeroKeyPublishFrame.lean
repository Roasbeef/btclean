import BtcLean.Impl.ISA.X86.VerifyZeroKeyDigestMove
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupPublishFrame

/-!
  # The saved empty key survives the digest publication

  P2SH preserves a saved signature and empty key when requested.

  Checked claims:
  * Digest publication keeps the saved vector and the original P2SH bit.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied released after ended : State}
  {r : Nat → Word}

/-- The verifier keeps its P2SH bit, conditional header and
both saved slots through the hash replacement and release. -/
theorem PublishedFrame.savedZeroKey (h : PublishedFrame m out)
    (saved : ZeroKeySaved flags signature m) :
    ZeroKeySaved flags signature out := by
  unfold PublishedFrame at h
  refine ⟨?_, ?_, fun bit => (saved.2.2 bit).preserve ?_⟩
  · rw [h _ _ (reserved.low (held (by decide)))]
    · exact saved.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · simp (disch := first | exact reserved.low (held (by decide)) |
      exact separate (by decide) (by decide) (by decide)) only [Output.Header, h]
    exact saved.2.1
  intro a k area gap
  apply h _ _ area
  all_goals exact gap _ _ (held (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
