import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankTag

/-!
  # The RV64 empty inline script after the nested count

  The second load still reads zero. The pointer and payload
  branches therefore both lead to the existing guard comparison.

  Checked claims:
  * The linked branch reaches the guard without a payload read or write.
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

/-- A zero inline tag skips both the pointer load and a payload
call, preserving exactly the count response through the guard site. -/
theorem blankEmpty (h : OutputWork entry (hashFrame + 512) bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64OutputWriterBase + 66)
    (tag : (readLE entry.mem (hashFrame + 540) 4).truncate 32 = 0) :
    CheckedArrives permissions s fun t =>
      OutputWork entry (hashFrame + 512) bytes t ∧ t.pc = coreRV64OutputWriterBase + 76 := by
  obtain ⟨mapped, ex⟩ := outputText (h.changes.writes.image image) size
  have obj := h.regs.2.1
  conv => lhs; rw [show s = ⟨coreRV64OutputWriterBase + 66, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  rw [blank_tag h tag, ite_eq_right (by decide)]
  rv_window mapped ex
  refine ⟨_, .refl, h.same ?_ rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
