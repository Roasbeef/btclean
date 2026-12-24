import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankTag

/-!
  # The measured inline RV64 size before a blank output

  The linked writer compares the tag against 28. The inline
  zero skips the pointer-backed subtraction and is passed directly
  to the checked CompactSize helper.

  Checked claims:
  * The count writer sees zero, the same stream and the +66 return.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : script.length ≤ 10000}
open BtcLean.Script.Sighash (blankOutput)
variable [supplied : Core.CallerMemory (BitVec 64)]

open private unchanged from BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputSize

/-- An inline zero bypasses the subtraction and reaches the
nested count call with the original receiver. -/
theorem blankSize (h : OutputWork entry (hashFrame + 512) bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (pc : s.pc = coreRV64OutputWriterBase + 42)
    (tag : (readLE entry.mem (hashFrame + 540) 4).truncate 32 = 0)
    (fits : bytes.length + 5 < 2 ^ 64) :
    CheckedArrives permissions s fun t =>
      OutputWork entry (hashFrame + 512) bytes t ∧
      CompactEntry bytes 0 (coreRV64OutputWriterBase + 66) t true := by
  obtain ⟨mapped, ex⟩ := outputText (h.changes.writes.image image) size
  obtain ⟨top, obj, ctx, _⟩ := h.regs
  conv => lhs; rw [show s = ⟨coreRV64OutputWriterBase + 42, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  rw [blank_tag h tag, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [ctx]
  refine ⟨_, .refl, h.same ?_ rfl, rfl, top, ⟨rfl, by decide, ex.2.field 66 2 (by decide)⟩,
    ⟨rfl, rfl⟩, by decide, h.stream, fits, h.changes.writes.guard guard⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
