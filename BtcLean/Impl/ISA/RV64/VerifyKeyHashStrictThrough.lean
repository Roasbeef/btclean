import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictCalls

/-!
  # Both RV64 width and value checks determine the retained pair

  The caller uses all fitting digits until a compact response
  reports failure. An earlier width failure bypasses that initial
  request. Both failures execute the same clearing call.

  Checked claims:
  * Every response sequence reaches the compact values of the independent parser.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.SecpParse (CompactResult compactResult compactCode compactBody compactField_length
  retained_bound reset_digits)
variable {reset : Bool} {z y : State}

/-- The compact object read by the verifier contains the two
in-range integers, or the all-zero pair after either overflow. -/
def Done (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (key left right : List UInt8) (v t a g : State) : Prop :=
  ∃ out, ParsedDer encode sig key (compactField (keptDigits left right))
    (compactField (keptDigits right left)) v t a g out

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both width failures and failed value checks execute the clearing
call and return a fully represented pair of zeros. -/
theorem Clears.through (clears : Clears a e)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (good : Spend.keyParses key = true)
    (bad : ¬(natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder)) :
    ResetThrough sig a e (Done encode sig key left right v t a) := by
  obtain ⟨f, call⟩ := clears.filled start h der size
  have empty : ([] : List UInt8).length ≤ 32 := by decide
  have pair := fitsPair (And.intro empty empty)
  refine ⟨f, call, call.reply pair sig, ?_⟩
  intro g reply
  unfold Done
  rw [(reset_digits bad).1, (reset_digits bad).2]
  exact call.success start h der size good pair (by decide +kernel) (by decide +kernel) reply

/-- Every strict pair reaches the same two retained fields as the
independent parser. This includes a failed normal reply, two
fitting zeros and either excessive width. -/
theorem Staged.through (state : Staged left right pad skip a d e)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (good : Spend.keyParses key = true)
    (pair : StrictFields signature.dropLast left right pad skip) :
    Through sig left right a e (Done encode sig key left right v t a) := by
  unfold Through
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
  rw [ite_eq_right fit]
  apply (state.toClear fit).through start h der size good
  intro values
  exact fit ⟨Nat.le_of_not_gt (fun wide => (pair.left.long wide).not_gt values.1),
    Nat.le_of_not_gt (fun wide => (pair.right.long wide).not_gt values.2)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
