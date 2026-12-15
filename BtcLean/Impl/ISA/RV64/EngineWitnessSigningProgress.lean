import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStep

/-!
  # The complete signing script loop

  Checked claims:
  * Each checked update appends one correct header to the edited prefix.
  * The decreasing number of untouched inputs reaches the full count.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {n : Nat} {z y w : State}

/-- The cursor, all original slots, and the measured script headers
advance together through the exact three stores and back edge. -/
theorem SigningCursor.next (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (loop : SigningCursor body i ptr code.length z n w)
    (valid : i < body.inputs.val.length) (lt : n < body.inputs.val.length) :
    ∃ b, CheckedTrace entry.space.outputs.grant w b ∧
      SigningCursor body i ptr code.length z (n + 1) b := by
  obtain ⟨b, path, loc, sp, thread, count, len, addr, cap, pos, idx, write⟩ :=
    loop.write entry copied valid lt
  have change : Framed w.mem b.mem (TxCopy.row n + 40) 24 := by
    rw [write]
    exact scriptEdit_frame
  have span : CloneSpan (TxCopy.row n + 40) 24 :=
    (CloneInput.fresh (lt.trans_le entry.tx.limits.inputs)).1.field (off := 40)
      (by decide) (by decide) (by decide)
  refine ⟨b, path, loc, ⟨sp, thread.trans loop.caller.2⟩, count.trans loop.count,
    ⟨len.trans loop.script.1, addr.trans loop.script.2.1, cap.trans loop.script.2.2⟩,
    pos.trans loop.selected, ?_, lt, loop.fields.array span change, ?_,
    loop.frame.trans (.array span change)⟩
  · rw [idx, loop.cursor, word, word, BitVec.ofNat_add]
    rfl
  rw [write]
  exact loop.data.edit lt

/-- Every copied input acquires precisely its signing script before
mode selection. The final count itself incurs no extra row access. -/
theorem SigningCursor.complete (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    {n : Nat} {w : State} (loop : SigningCursor body i ptr code.length z n w)
    (valid : i < body.inputs.val.length) :
    ∃ b, CheckedTrace entry.space.outputs.grant w b ∧
      SigningCursor body i ptr code.length z body.inputs.val.length b := by
  by_cases eq : n = body.inputs.val.length
  · subst n
    exact ⟨w, .refl, loop⟩
  have lt := lt_of_le_of_ne loop.bound eq
  obtain ⟨u, path, more⟩ := loop.next entry copied valid lt
  obtain ⟨b, last, full⟩ := more.complete entry copied valid
  exact ⟨b, path.trans last, full⟩
termination_by body.inputs.val.length - n

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
