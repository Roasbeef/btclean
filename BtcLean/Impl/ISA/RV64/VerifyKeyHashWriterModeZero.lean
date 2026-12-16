import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeTest

/-!
  # The nonselected NONE and SINGLE sequence on RV64

  The clear branch writes a different local word from the
  ordinary sequence copy. Its return jumps back to the same test.

  Checked claims:
  * The four-byte argument at +148 is exactly zero.
  * The checked +882 continuation jumps to the common +678 site.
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

/-- The clear branch uses the zero register to store four bytes
at the pointer passed to SHA and calls its actual method. -/
theorem zeroCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 870, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 882 ∧
      t.regs 10 = context ∧ t.regs 11 = hashFrame + 148 ∧ t.regs 12 = 4 ∧
      InputRegs q i j t.regs ∧ t.mem = storeLE 4 m (hashFrame + 148) 0) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  rv_stores mapped ex as written with [top]
  exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

/-- The checked jump after the zero sequence write returns directly
to the count test without changing the frame. -/
theorem zeroBack
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size) :
    CheckedTrace permissions ⟨coreRV64SignatureHashBase + 882, r, m⟩
      ⟨coreRV64SignatureHashBase + 678, r, m⟩ := by
  suffices CheckedArrives permissions ⟨coreRV64SignatureHashBase + 882, r, m⟩
      (fun t => t = ⟨coreRV64SignatureHashBase + 678, r, m⟩) by
    obtain ⟨_, run, rfl⟩ := this
    exact run
  rv_window mapped ex
  exact ⟨_, .refl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
