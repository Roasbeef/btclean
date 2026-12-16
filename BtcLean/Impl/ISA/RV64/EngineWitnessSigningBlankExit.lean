import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBlankProgress

/-!
  # The sequence-edit entry after blanking

  Checked claims:
  * SINGLE recovers the input count from the surviving working header.
  * All three branches preserve both tables and the selected index.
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

open BtcLean.Script.Sighash

variable {z y w x : State} {len seq blank : Nat}

/-- The mode-specific sequence tests use the entire input count and a cursor. -/
def SigningSequenceAt (body : TxBody) (method : UInt8) (n : Nat) (x : State) : Prop :=
  x.pc = btcdRV64CalcSignatureHashBase + (if isNone method.toUInt32 then 754 else 702) ∧
    x.regs 5 = word body.inputs.val.length ∧ x.regs 6 = word n

/-- NONE and SINGLE start at the first input. All other modes skip sequence edits. -/
def SigningSequenceChoice (body : TxBody) (method : UInt8) (x : State) : Prop :=
  if isNone method.toUInt32 || isSingle method.toUInt32 then SigningSequenceAt body method 0 x
  else x.pc = btcdRV64CalcSignatureHashBase + 414

/-- A read-only transition retaining the caller and selected index
preserves the signing view at the same edit positions. -/
theorem SigningState.same (work : SigningState body i method ptr len z seq blank w)
    (top : x.regs 2 = signingSP) (g : x.regs 27 = w.regs 27)
    (idx : x.regs 9 = w.regs 9) (mem : x.mem = w.mem) :
    SigningState body i method ptr len z seq blank x :=
  ⟨⟨top, g.trans work.caller.2⟩, idx.trans work.selected, mem.symm ▸ work.header,
    mem.symm ▸ work.data, mem.symm ▸ work.frame⟩

/-- SINGLE blanks exactly the prefix before the selected output.
The checked exit starts its sequence loop with the full input count. -/
theorem SigningState.blanked (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (work : SigningState body i method ptr code.length z 0 0 w)
    (choice : ModePoint body i method w) :
    ∃ x v, CheckedTrace entry.space.outputs.grant w x ∧ CheckedTrace permissions x v ∧
      SigningState body i method ptr code.length z 0 (TxCopy.blankCount i method.toUInt32) v ∧
      SigningSequenceChoice body method v := by
  by_cases single : isSingle method.toUInt32
  · have none := signingNotNone single
    simp only [ModePoint, none, Bool.false_eq_true, single, ↓reduceIte] at choice
    have valid : i < body.outputs.val.length := lt_of_not_ge (fun h => regular ⟨single, h⟩)
    obtain ⟨x, run, full, pc, idx⟩ :=
      work.blanks entry copied single valid choice.1 choice.2.1 (Nat.zero_le _)
    have img := entry.signing.after (copied.kept.kept.trans full.frame.kept)
    obtain ⟨v, step, pos, sp, count, zero, picked, thread, mem⟩ :=
      signingBlankExit (p := permissions) img.1 img.2.1 full.caller.1 (readable (by decide))
        (by decide) (idx.trans full.selected.symm)
    rw [← pc] at step
    rw [TxCopy.blankCount, ite_eq_left single]
    refine ⟨x, v, run, step, full.same sp thread picked mem, ?_⟩
    simp only [SigningSequenceChoice, none, single, Bool.or_true, ↓reduceIte, SigningSequenceAt,
      Bool.false_eq_true]
    exact ⟨pos, count.trans full.header.count, zero⟩
  rw [TxCopy.blankCount, ite_eq_right single]
  refine ⟨w, w, .refl, .refl, work, ?_⟩
  by_cases none : isNone method.toUInt32
  · rw [ModePoint, ite_eq_left none] at choice
    simp only [SigningSequenceChoice, none, Bool.true_or, ↓reduceIte, SigningSequenceAt]
    exact choice
  rw [ModePoint, ite_eq_right none, ite_eq_right single] at choice
  simpa [SigningSequenceChoice, single, none] using choice

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
