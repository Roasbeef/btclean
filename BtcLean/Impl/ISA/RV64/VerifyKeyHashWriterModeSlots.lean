import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeStart

/-!
  # The mode-dependent fields of the RV64 input loop

  The offset at +72 is needed only for the first ANYONECANPAY
  lookup. Subsequent local writes can reuse that space.

  Checked claims:
  * All six persistent fields survive bounded input writes.
  * The selected offset comes from the original transaction index.
  * The setup leaves the upper caller and its link intact.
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

/-- The mask, count, mode comparison and the two pointers remain
live for the entire input loop. -/
def Slots (body : TxBody) (method : UInt8) (m : Memory) : Prop :=
  readLE m (hashFrame + 8) 8 = word method.toNat &&& 31 ∧
  readLE m (hashFrame + 16) 8 = mask method ∧
  readLE m (hashFrame + 24) 8 = word (inputCount body method.toUInt32) ∧
  readLE m (hashFrame + 32) 8 = hashFrame + 152 ∧
  readLE m (hashFrame + 40) 8 = comparison method ∧
  readLE m (hashFrame + 64) 8 = hashFrame + 144

/-- The linked setup preserves both masks and the count, installs
the local pointers and makes the selected byte offset available. -/
theorem setup_slots (h : AtInputs body i method entry s) :
    let heap := setup method s.mem i
    Slots body method heap ∧ readLE heap (hashFrame + 72) 8 = word (104 * i) := by
  simp (disch := decide) only [Slots, setup, store64, DisjointRead.read_field,
    Scan.read_eight, h.live.modes.1, h.live.modes.2, h.count, true_and]

/-- Each input update preserves the mode and both measured argument pointers. -/
theorem Slots.after (old : Slots body method m) (h : InputChanges m heap) :
    Slots body method heap := by
  unfold InputChanges at h
  simpa (disch := exact away (by decide)) only [Slots, h] using old

/-- The setup touches no saved verifier register. -/
theorem setup_saved (old : HashSaved r m) (i : Nat) :
    HashSaved r (setup method m i) := by
  simpa (disch := decide) only [HashSaved, setup, store64, DisjointRead.read_field] using old

/-- The caller's four stores all fit in its 48-byte local range. -/
theorem setup_frame (m : Memory) (i : Nat) :
    Framed m (setup method m i) (hashFrame + 32) 48 := by
  intro a n gap
  unfold setup
  exact ((gap.storeField 8 8 (by decide)).read_store _ _).trans
    (((gap.storeField 32 8 (by decide)).read_store _ _).trans
      (((gap.storeField 0 8 (by decide)).read_store _ _).trans
        ((gap.storeField 40 8 (by decide)).read_store _ _)))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
