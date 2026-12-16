import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactEntry

/-!
  # The caller state at the RV64 input count write

  The two branches use a common save slot at offset 24. The
  full-vector path fills it before the call. ANYONECANPAY leaves
  the slot untouched until the return.

  Checked claims:
  * The count spill preserves all checker saves, masks and stream bytes.
  * Each branch returns to an executable instruction of SignatureHash.
  * Every effective input count is positive and fits in sixteen bits.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {body : TxBody} {method : UInt8} {i n : Nat}

open Script.Sighash (anyoneCanPay)
open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize

variable {bytes : List UInt8}

/-- A present input makes each effective count nonzero, and the
weight limit bounds both counts by 32768. -/
theorem countBounds (limits : Spend.TxLimits body) (valid : i < body.inputs.val.length)
    (method : UInt8) : 0 < inputCount body method.toUInt32 ∧
      inputCount body method.toUInt32 ≤ 2 ^ 15 := by
  have := limits.inputs
  unfold inputCount
  split <;> omega

/-- Both return links identify executable instructions in the caller. -/
theorem countLink_access
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (method : UInt8) : TextAccess permissions (countLink method) 2 := by
  unfold countLink
  split
  · exact ⟨by decide, ex.2.field 270 2 (by decide)⟩
  exact ⟨by decide, ex.2.field 1272 2 (by decide)⟩

/-- The only possible store affects the count slot. -/
theorem countMem_frame (m : Memory) (body : TxBody) (method : UInt8) :
    Framed m (countMem m body method) (hashFrame + 24) 8 := by
  intro a n gap
  unfold countMem
  split
  · rfl
  exact gap.read_store _ _

/-- Storing a count at offset 24 with the branch registers preserved
leaves the entire signing invariant intact. -/
theorem Live.count (h : Live s i method bytes t)
    (same : ∀ j, j ∈ [2, 3, 4, 8, 9, 20, 21, 27] → u.regs j = t.regs j)
    (frame : Framed t.mem u.mem (hashFrame + 24) 8) : Live s i method bytes u := by
  refine ⟨(same 2 (by decide)).trans h.top,
    ⟨(same 3 (by decide)).trans h.platform.1, (same 4 (by decide)).trans h.platform.2⟩,
    ⟨(same 8 (by decide)).trans h.sources.1, (same 21 (by decide)).trans h.sources.2⟩,
    ⟨(same 9 (by decide)).trans h.index.1, (same 27 (by decide)).trans h.index.2⟩,
    (same 20 (by decide)).trans h.receiver, ?_, ?_, below_trans h.writes ?_,
    h.stream.after frame (away (by decide))⟩
  · unfold Framed at frame
    simpa (disch := exact away (by decide)) only [HashSaved, frame] using h.saved
  · unfold Framed at frame
    simpa (disch := exact away (by decide)) only [frame] using h.modes
  exact fun a n gap => frame a n (gap.storeField 360 8 (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
