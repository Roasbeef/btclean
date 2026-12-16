import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputSelect

/-!
  # The RV64 SINGLE temporary output

  The linked caller builds a local 40-byte output immediately
  below the other signing locals. The script is inline and empty.

  Checked claims:
  * Six stores change only the temporary record.
  * The amount is all ones and the measured size tag is zero.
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

/-- The caller's six stores initialize a local amount and script. -/
def blank (m : Memory) : Memory :=
  let m := store64 m (hashFrame + 512) 0
  let m := store64 m (hashFrame + 520) 0
  let m := store64 m (hashFrame + 528) 0
  let m := storeLE 4 m (hashFrame + 536) 0
  let m := storeLE 4 m (hashFrame + 540) 0
  store64 m (hashFrame + 504) (-1)

/-- All stores lie in the local 40-byte output. -/
theorem blank_frame (m : Memory) : Framed m (blank m) (hashFrame + 504) 40 := by
  intro a n gap
  unfold blank
  exact ((gap.storeField 0 8 (by decide)).read_store _ _).trans
    (((gap.storeField 36 4 (by decide)).read_store _ _).trans
      (((gap.storeField 32 4 (by decide)).read_store _ _).trans
        (((gap.storeField 24 8 (by decide)).read_store _ _).trans
          (((gap.storeField 16 8 (by decide)).read_store _ _).trans
            ((gap.storeField 8 8 (by decide)).read_store _ _)))))

/-- The local amount is maximal and the inline script has length zero. -/
theorem blank_fields (m : Memory) :
    readLE (blank m) (hashFrame + 504) 8 = -1 ∧
    (readLE (blank m) (hashFrame + 540) 4).truncate 32 = 0 := by
  refine ⟨readLE_store64 _ _ _, ?_⟩
  unfold blank
  rw [DisjointRead.read_store (away (by decide))]
  exact readLE_store32 _ _ 0

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
