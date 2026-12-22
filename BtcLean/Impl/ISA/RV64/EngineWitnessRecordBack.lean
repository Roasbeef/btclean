import BtcLean.Impl.ISA.RV64.EngineWitnessRecordFrame

/-!
  # The actual RV64 signature verifier record return

  Checked claims:
  * The selected arm clears fourteen slots before returning either
    a filled verifier and nil or the zero record and the parse error.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y : State}

set_option maxHeartbeats 1500000 in
-- The two branches share the clear and carry all fields through the return.
/-- The outer parser returns the selected verifier and interface
to its caller at the checked resumption address. -/
theorem VerifierSelected.recordWith (choice : VerifierSelected t w y)
    (engine : t.regs 16 = window 0)
    (code : Loaded live old y.mem btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier
      (TextAccess permissions btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)) :
    ∃ b, VerifierRecord t w y b := by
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
  have write : Span permissions.writable parserSP 240 := writable (by decide) (by decide)
  have read : Span permissions.readable parserSP 240 := readable (by decide)
  obtain ⟨z, path, pc, mem, regs⟩ :=
    clearRecord code.1 code.2.1 safe write (by decide) choice.arm.1 ok
  rw [← branch] at path
  have blank : Framed y.mem z.mem (parserSP + 64) 112 := by
    rw [mem]
    exact parserClear_framed _ _ 14 (by decide)
  have clean := code.after (recordKept blank)
  have link := (blank _ _ (separate (by decide) (by decide) (by decide))).trans choice.links.1
  have top := (regs 2 (by split <;> decide)).trans choice.arm.1
  have thread := regs 27 (by split <;> decide)
  unfold VerifierRecord
  dsimp only
  unfold ok at pc regs
  cases bit : decide (w.regs 11 = 0) <;>
    simp only [bit, Bool.false_eq_true, ↓reduceIte] at arm pc regs
  · obtain ⟨_, tag, obj⟩ := arm
    have zero := clearRecord_word y.mem parserSP
    rw [← mem] at zero
    have back := recordError clean.1 clean.2.1 read (by decide) link top
      ((regs 11 (by decide)).trans tag) ((regs 12 (by decide)).trans obj)
      zero t.regs (w.regs 10)
    rw [← pc, thread] at back
    obtain ⟨before, b, trace, op, step, result⟩ := back
    refine ⟨b, ⟨before, b, path.trans trace, op, step, rfl⟩, ?_⟩
    rw [mem] at result
    exact result
  obtain ⟨_, vm, script, len, cap, sigLen, short, room, tag⟩ := arm
  have fill := recordFill clean.1 clean.2.1 safe write (by decide) read top
    (recordSaved blank choice.saved) ((regs 5 (by decide)).trans (vm.trans engine.symm))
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
  have back := recordReturn (clean.after (recordKept writes)).1 clean.2.1 read
    (by decide) saved stack ptr length space store
  rw [← next, tls, thread, method', (regs 10 (by decide)).trans tag] at back
  obtain ⟨before, b, trace, op, step, result⟩ := back
  refine ⟨b, ⟨before, b, (path.trans filled).trans trace, op, step, rfl⟩, ?_⟩
  rw [fields, mem, (regs 10 (by decide)).trans tag] at result
  exact result

/-- The original parser entry supplies the selected receiver and the
loaded code at the record branch. -/
theorem VerifierSelected.record (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    ∃ b, VerifierRecord t w y b := by
  have code := (entry.code (base := btcdRV64ParseBaseSigVerifierBase)
    (bytes := btcdRV64ParseBaseSigVerifier) 6 rfl).after run.start.1.kept
  rw [← run.regs.2.2.2.1, ← choice.mem] at code
  exact choice.recordWith entry.engine code

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
