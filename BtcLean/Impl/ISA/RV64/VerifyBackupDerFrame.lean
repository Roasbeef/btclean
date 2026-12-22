import BtcLean.Impl.ISA.RV64.VerifyBackupReturnState
import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperReads

/-!
  # The flagged RV64 caller across the signature helper

  Before EvalChecksig stores a status word, its writes are confined to a
  private frame and a temporary allocation. Neither covers the saved copy,
  the selector, the guard or either set of saved registers.

  Checked claims:
  * The signature helper preserves both frames and the saved P2SH copy.
  * A nested DER scratch write stays within the helper's private area.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word}

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open KeyHash (PreservesCaller)

open KeyHash (HelperReads deleteScratch)
open Core.SequencePool (signatureBuffer)

/-- Each subfield outside the private frame and temporary push buffer
keeps its value across a checked helper call. -/
theorem helperField {a : Word} {k : Nat} (same : HelperReads m heap)
    (low : DisjointRead deleteScratch 576 a k)
    (high : DisjointRead signatureBuffer 784 a k)
    (i n : Nat) (hi : i + n ≤ k) :
    readLE heap (a + word i) n = readLE m (a + word i) n :=
  same _ _ (low.field i n hi) (high.field i n hi)

/-- The nested signature checker uses a prefix of the same private area. -/
theorem nestedHelper {last : Memory} (same : HelperReads m heap)
    (frame : Framed heap last deleteScratch 336) : HelperReads m last := by
  intro a n gap buf
  exact (frame a n (by simpa using gap.storeField 0 336 (by decide))).trans (same a n gap buf)

/-- Both save areas and the original P2SH selection and stack copy
survive the helper's frame and push-buffer writes. -/
theorem ReturnState.helper (caller : ReturnState flags left right s m)
    (small : left.length ≤ 520) (size : right.length ≤ 520)
    (same : HelperReads m heap) : ReturnState flags left right s heap := by
  have inner := helperField (a := child sp) (k := 1744) same (away (by decide)) (away (by decide))
  have outer := helperField (a := sp) (k := 720) same (away (by decide)) (away (by decide))
  obtain ⟨saved, entered, before⟩ := caller.inner
  refine ⟨caller.call, ⟨saved, entered, before.trans ?_⟩, caller.outer.after ?_,
    (outer 8 8 (by decide)).trans caller.bit,
    caller.copy.after small size ?_ ?_, ?_, ?_⟩
  · intro off _ hi
    simpa [word] using inner off.toNat 8 hi
  · intro off _ hi
    simpa [word] using outer off.toNat 8 hi
  · exact helperField same (away (by decide)) (away (by decide))
  · exact helperField same (away (by decide)) (away (by decide))
  · exact (same _ _ (away (by decide)) (away (by decide))).trans caller.cell
  exact (same _ _ (away (by decide)) (away (by decide))).trans caller.key

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
