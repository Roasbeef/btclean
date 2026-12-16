import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSkipCall

/-!
  # RV64 Core resumes from an empty script

  The returned count call leaves the zero-length inline object
  unchanged. Both tests bypass payload and cleanup calls. The
  SIGHASH_ALL mode directs the caller to copy the actual sequence.

  Checked claims:
  * An empty temporary takes the short path through +884.
  * The caller saves the correct record offset before +656.
  * The offset store preserves the receiver and the input slots.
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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}


/-- With zero bytes in the inline script and method one, the
loaded path rejoins the sequence writer with the original offset. -/
theorem skipBack
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : InputFields body m)
    (zero : readLE m (hashFrame + 532) 4 = 0) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 618, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 656 ∧ InputRegs q i j t.regs ∧
      t.mem = store64 m hashFrame (word (104 * j))) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [zero, ite_eq_left (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [slots.2.2.2.2.1, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [top, offset]
  exact ⟨writableAt (by decide), _, .refl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

/-- Saving a row offset at the bottom of the frame leaves all
higher input slots and the SHA receiver unchanged. -/
theorem InputCursor.offsetStore (h : InputCursor entry body i j bytes s)
    (regs : InputRegs entry.regs i j t.regs) (v : Word)
    (mem : t.mem = store64 s.mem hashFrame v) :
    InputCursor entry body i j bytes t := by
  have frame : Framed s.mem t.mem hashFrame 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  have change : InputChanges s.mem t.mem := by
    intro a n low _
    exact frame a n (low.storeField (hashFrame.toNat - 0x7000) 8 (by decide))
  exact ⟨regs, change.saved h.saved, change.fields h.slots, below_trans h.writes change.writes,
    h.stream.after frame (away (by decide))⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
