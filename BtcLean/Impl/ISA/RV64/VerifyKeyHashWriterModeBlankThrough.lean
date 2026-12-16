import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankBack
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankAmount
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankSize
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankEmpty

/-!
  # Every RV64 response for a substituted output

  A substituted output writes the maximal amount and one
  CompactSize zero. The helper restores the caller through +1214.
  No payload call is part of this trace.

  Checked claims:
  * A continuation retains both admitted writes and the exact caller.
  * A concrete execution witnesses the next position.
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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : hash.length = 20}
open BtcLean.Script.Sighash (blankOutput)
variable {P Q : State → Prop}

/-- The two linked writes and the checked return to +1214 are
followed by the next checked comparison in the signing routine. -/
def BlankStep (bytes : List UInt8) (s : State) (next : State → Prop) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧
    WriteThrough bytes (Codec.encode blankOutput.value) (coreRV64OutputWriterBase + 42)
      call fun back => ∃ start, CheckedTrace permissions back start ∧
        CompactThrough (bytes ++ Codec.encode blankOutput.value) 0
          (coreRV64OutputWriterBase + 66) start
          (fun counted => ∃ returned, CheckedTrace permissions counted returned ∧
            returned.pc = coreRV64SignatureHashBase + 1214 ∧
            ∃ out, CheckedTrace permissions returned out ∧ next out) true

/-- The next action follows the same amount and zero-length writes. -/
theorem BlankStep.extend (h : BlankStep bytes s P)
    (step : ∀ {out}, P out → Q out) : BlankStep bytes s Q := by
  obtain ⟨call, path, wrote⟩ := h
  refine ⟨call, path, wrote.extend ?_⟩
  rintro back ⟨start, run, count⟩
  refine ⟨start, run, count.extend ?_⟩
  rintro counted _ ⟨returned, ret, pc, out, check, answer⟩
  exact ⟨returned, ret, pc, out, check, step answer⟩

/-- There is an actual response sequence through both writes to
a reached state after the index increment. -/
theorem BlankStep.witness (h : BlankStep bytes s P) : ∃ out, P out := by
  obtain ⟨_, _, wrote⟩ := h
  obtain ⟨_, _, _, _, _, _, _, count⟩ := wrote.witness
  obtain ⟨_, _, _, _, _, out, _, answer⟩ := count.witness
  exact ⟨out, answer⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
