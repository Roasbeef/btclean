import SailExecuteKeyBuildSelect

/-!
  # The paired verifier record return

  The verifier clears the same 112 bytes on either branch.
  Success stores the saved operands, receiver and method. The
  error branch returns the existing interface instead.

  Checked claims:
  * Either measured branch returns to the constructor after the
    same record initialization.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.Split (regs)
open PushFixture (ram below)
open EngineWitness (separate writable outside)
open BtcLean.Impl.ISA.Scan (Framed)
open Execute (clearRecord parserClear_framed clearRecord_word recordError recordFill
  recordStore_framed recordStore recordReturn)
open EngineWitness.KeyHash (ParserEntry parserSP ParseReturned VerifierSelected VerifierRecord
  recordKept recordSaved)

set_option maxRecDepth 65536

variable {m : Memory} {body : TxBody} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {a s t u w y : State} {method : UInt8}

/-- The actual verifier record RET after zeroing, with a fill on success. -/
abbrev RecordReturn (y b : State) : Prop :=
  PairedReturn ram btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier y (· = b)

/-- The checked verifier builds its record from the selected arm
and returns the resulting fields to the constructor in both models. -/
theorem buildRecord (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    ∃ b, VerifierRecord t w y b ∧ RecordReturn y b := by
  have code := (entry.code (base := btcdRV64ParseBaseSigVerifierBase)
    (bytes := btcdRV64ParseBaseSigVerifier) 6 rfl).after run.start.1.kept
  rw [← run.regs.2.2.2.1, ← choice.mem] at code
  let ok := decide (w.regs 11 = 0)
  have arm := choice.arm.2.2
  have branch : y.pc = btcdRV64ParseBaseSigVerifierBase + (if ok then 220 else 356) := by
    unfold ok
    split at arm <;> rename_i test
    · rw [ite_eq_left test]
      exact arm.1
    rw [ite_eq_right test]
    exact arm.1
  have safe : DisjointRead parserSP 240 btcdRV64ParseBaseSigVerifierBase
      btcdRV64ParseBaseSigVerifier.size :=
    outside (by decide) (by decide) code.2.2.1 code.2.2.2
  have write : Span parseVerifierText.writable parserSP 240 := writable (by decide) (by decide)
  have read : Span parseVerifierText.readable parserSP 240 := below (by decide)
  obtain ⟨z, path, pc, mem, regs⟩ :=
    clearRecord (p := parseVerifierText) code.1 (restricted code.2.1)
      safe write (by decide) choice.arm.1 ok
  rw [← branch] at path
  have blank : Framed y.mem z.mem (parserSP + 64) 112 := by
    rw [mem]
    exact parserClear_framed _ _ 14 (by decide)
  have clean := code.after (recordKept blank)
  have link := (blank _ _ (separate (by decide) (by decide) (by decide))).trans choice.links.1
  have top := (regs 2 (by split <;> decide)).trans choice.arm.1
  have thread := regs 27 (by split <;> decide)
  unfold ok at pc regs
  cases bit : decide (w.regs 11 = 0) <;>
    simp only [bit, Bool.false_eq_true, ↓reduceIte] at arm pc regs
  · obtain ⟨_, tag, obj⟩ := arm
    have zero := clearRecord_word y.mem parserSP
    rw [← mem] at zero
    have back := recordError (p := parseVerifierText) clean.1
      (restricted clean.2.1) read (by decide) link top
      ((regs 11 (by decide)).trans tag) ((regs 12 (by decide)).trans obj)
      zero t.regs (w.regs 10)
    rw [← pc, thread] at back
    obtain ⟨before, b, trace, op, step, result⟩ := back
    obtain ⟨ret, paired⟩ := returnPair (t := b) parseVerifierFetches code.2.1 code.1
      ⟨before, b, path.trans trace, op, step, rfl⟩
    refine ⟨b, ⟨ret, ?_⟩, paired⟩
    rw [bit]
    rw [mem] at result
    exact result
  obtain ⟨_, vm, script, len, cap, sigLen, short, room, tag⟩ := arm
  have fill := recordFill (p := parseVerifierText) clean.1
      (restricted clean.2.1) safe write (by decide) read top
    (recordSaved blank choice.saved) ((regs 5 (by decide)).trans (vm.trans entry.engine.symm))
    ((regs 6 (by decide)).trans script) ((regs 7 (by decide)).trans len)
    ((regs 24 (by decide)).trans cap) ((regs 12 (by decide)).trans sigLen)
    ((regs 25 (by decide)).trans short) ((regs 8 (by decide)).trans room)
  rw [← pc] at fill
  obtain ⟨c, filled, next, fields, stack, tls, method', ptr, length, space⟩ := fill
  have writes : Framed z.mem c.mem (parserSP + 64) 112 := by
    rw [fields]
    exact recordStore_framed _ _ _ _
  have store : c.mem = recordStore z.mem parserSP t.regs (c.regs 10) := by
    rw [method', fields]
  have saved := (writes _ _ (separate (by decide) (by decide) (by decide))).trans link
  have back := recordReturn (p := parseVerifierText) (clean.after (recordKept writes)).1
      (restricted clean.2.1) read
    (by decide) saved stack ptr length space store
  rw [← next, tls, thread, method', (regs 10 (by decide)).trans tag] at back
  obtain ⟨before, b, trace, op, step, result⟩ := back
  obtain ⟨ret, paired⟩ := returnPair (t := b) parseVerifierFetches code.2.1 code.1
    ⟨before, b, (path.trans filled).trans trace, op, step, rfl⟩
  refine ⟨b, ⟨ret, ?_⟩, paired⟩
  rw [bit]
  rw [fields, mem, (regs 10 (by decide)).trans tag] at result
  exact result

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.buildRecord

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
