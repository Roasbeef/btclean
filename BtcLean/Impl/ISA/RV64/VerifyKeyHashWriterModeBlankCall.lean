import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputCall

/-!
  # The RV64 substituted output call

  Each earlier SINGLE position uses the same pointer to the
  local output. The call retains the old index and offset while
  passing the actual all-ones amount and script pointer.

  Checked claims:
  * The substitution branch reaches the +1214 link.
  * The six checked stores preserve the caller and running stream.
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

open private follow from BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputCall

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Earlier SINGLE positions call the loaded output writer with
the actual blank fields and unchanged loop counters. -/
theorem Sending.blankCall (h : Sending entry body i method bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (bounded : i < 2 ^ 15) (active : j < outputCount body i method.toUInt32)
    (earlier : isSingle method.toUInt32 ∧ j < i) (pos : OutputSite body i j method s) :
    CheckedArrives permissions s fun t =>
      t.pc = coreRV64OutputWriterBase ∧ t.regs 1 = coreRV64SignatureHashBase + 1214 ∧
      t.regs 10 = context ∧ t.regs 11 = -1 ∧ t.regs 12 = hashFrame + 512 ∧
      OutputRegisters j t.regs ∧ Sending entry body i method bytes t ∧
      readLE t.mem (hashFrame + 504) 8 = -1 ∧
      (readLE t.mem (hashFrame + 540) 4).truncate 32 = 0 := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  obtain ⟨top, gp, tp⟩ := h.base
  obtain ⟨ctx, txreg, selected⟩ := h.args
  obtain ⟨⟨index, obj, limit, neg⟩, v, path⟩ :=
    pos.select mapped ex top selected bounded active h.mode
  rw [ite_eq_left earlier] at path
  have frame := blank_frame s.mem
  have changed : InputChanges s.mem (blank s.mem) := fun a n _ high =>
    frame a n (high.storeField 432 40 (by decide))
  have slots : readLE (blank s.mem) (hashFrame + 8) 8 = word method.toNat &&& 31 :=
    (frame _ _ (away (by decide))).trans h.mode
  refine follow path ?_
  rv_window mapped ex
  rv_stores mapped ex as written with [top, neg]
  refine ⟨_, .refl, rfl, rfl, ctx, rfl, obj, ⟨index, obj, limit, neg⟩, ?_, blank_fields _⟩
  exact ⟨⟨top, gp, tp⟩, h.count, h.args, slots, changed.saved h.saved,
    below_trans h.writes changed.writes, h.stream.after frame (away (by decide))⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
