import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountBack

/-!
  # The live RV64 caller at the start of input serialization

  The saved size and stream at the join both refer to the original
  selected transaction. Any checked script code has this same prefix.

  Checked claims:
  * The count call restores the caller with the new SHA receiver.
  * At +274 the active input count is present and nonzero.
  * The measured prefix agrees with the signing preimage.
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
variable {tx : Tx} {coin : Coin} {input : TxIn} {script : List UInt8}

/-- A callee preserving the ABI and the caller's saves while advancing
the SHA stream restores the signing invariant for the new bytes. -/
theorem Live.advance {before after : List UInt8} (h : Live s i method before t)
    (kept : ParserKept t.regs u.regs) (change : Changes t.mem u.mem)
    (stream : Core.Sha.Buffered u.mem context after) : Live s i method after u :=
  ⟨(kept 2 (by decide)).trans h.top,
    ⟨(kept 3 (by decide)).trans h.platform.1, (kept 4 (by decide)).trans h.platform.2⟩,
    ⟨(kept 8 (by decide)).trans h.sources.1, (kept 21 (by decide)).trans h.sources.2⟩,
    ⟨(kept 9 (by decide)).trans h.index.1, (kept 27 (by decide)).trans h.index.2⟩,
    (kept 20 (by decide)).trans h.receiver, change.saved h.saved, change.modes h.modes,
    below_trans h.writes change.writes, stream⟩

/-- The effective count is now on the stack and in the SHA stream.
The original checker is still live at the entry to the input loop. -/
structure AtInputs (body : TxBody) (i : Nat) (method : UInt8) (entry t : State) : Prop where
  /-- Both count paths now begin setup for the first input. -/
  pc : t.pc = coreRV64SignatureHashBase + 274
  /-- The count loop has at least one effective input. -/
  positive : 0 < inputCount body method.toUInt32
  /-- The stack slot agrees with the effective size. -/
  count : readLE t.mem (hashFrame + 24) 8 = word (inputCount body method.toUInt32)
  /-- The caller arguments, original saves and count prefix are still available. -/
  live : Live entry i method (inputPrefix body method.toUInt32) t

/-- The bytes actually written at the count return are the leading
bytes of the independent legacy signing preimage for any script code. -/
theorem AtInputs.prefix (h : AtInputs body i method s t) (valid : i < body.inputs.val.length)
    (code : List UInt8) :
    Core.Sha.Buffered t.mem context
      ((Script.Sighash.legacyPreimage code body i method.toUInt32).take
        (inputPrefix body method.toUInt32).length) := by
  rw [Core.Legacy.inputPrefix_take valid]
  exact h.live.stream

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every return from the effective count call reaches the input
loop with the exact saved count and the corresponding byte stream. -/
theorem CountSite.resume (h : CountSite body i method s t u)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits body) (valid : i < body.inputs.val.length)
    (post : CompactPost u (countLink method) (inputPrefix body method.toUInt32) v) :
    ∃ w, CheckedTrace permissions v w ∧ AtInputs body i method s w := by
  have current := h.live.advance post.kept post.changes post.stream
  obtain ⟨mapped, ex⟩ := (current.writes.image image).signatureHash size
  have full (all : anyoneCanPay method.toUInt32 = false) :
      v.regs 18 = word body.inputs.val.length ∧
      readLE v.mem (hashFrame + 24) 8 = word body.inputs.val.length := by
    obtain ⟨count, saved⟩ := h.full all
    exact ⟨(post.kept 18 (by decide)).trans count,
      (post.changes _ _ (away (by decide)) (away (by decide))).trans saved⟩
  obtain ⟨w, run, pc, held, localFrame, slot⟩ := countBack mapped ex current.top limits valid full
  rw [← post.pc] at run
  exact ⟨w, run, pc, (countBounds limits valid method).1, slot, current.count held localFrame⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
