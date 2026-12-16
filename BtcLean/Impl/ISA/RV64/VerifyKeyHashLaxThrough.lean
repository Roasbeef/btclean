import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxRequest
import BtcLean.Impl.ISA.Core.SecpLaxReadback

/-!
  # All compact responses to lax RV64 INTEGERs

  Checked claims:
  * The measured compact replies and both overflow paths agree on the retained scalars.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent LaxFields compactField keptDigits Faithful)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args EmptySlot)
open Strict (Route Transfer)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {ptr address array : Word} {hash signature key left right : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g v w z : State} {pad skip : Nat}

open Core.SecpParse (compactField_value kept_width_of_head)
open Strict (Done fitsPair Clears)
variable {sig : Nat → Nat → Vector UInt8 64}

/-- All admitted responses yield the retained scalars. Excessive width
reaches clearing directly. Fitting bytes that encode an out-of-range value
reach clearing through the actual compact parser's zero response. -/
theorem Staged.through (state : Staged left right skip a d e)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (good : Spend.keyParses key = true)
    (fields : LaxFields signature.dropLast left right pad skip) :
    Strict.Through sig left right a e (Done encode sig key left right v t a) := by
  unfold Strict.Through
  by_cases fit : left.length ≤ 32 ∧ right.length ≤ 32
  · rw [ite_eq_left fit]
    have compact := fitsPair fit
    obtain ⟨f, call⟩ := state.filled start h der size fit
    refine ⟨f, call, call.reply compact sig, ?_⟩
    intro g reply
    by_cases small : natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder
    · rw [ite_eq_left small, Done, keptDigits, ite_eq_left small, keptDigits,
        ite_eq_left small.symm]
      exact call.success start h der size good compact
        (by rw [compactField_value]; exact small.1)
        (by rw [compactField_value]; exact small.2) reply
    rw [ite_eq_right small]
    have reset := call.failed start h der size compact
      (by rw [compactField_value, compactField_value]; exact small) reply
    exact reset.through start h der size good small
  have ready := state.ready
  rw [ite_eq_right fit] at ready ⊢
  have reset : Clears a e := ⟨e, .refl, ready, state.held, state.saved, state.frame⟩
  apply reset.through start h der size good
  intro values
  have lo := kept_width_of_head fields.left right
  have hi := kept_width_of_head fields.right left
  rw [keptDigits, ite_eq_left values] at lo
  rw [keptDigits, ite_eq_left values.symm] at hi
  exact fit ⟨lo, hi⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
