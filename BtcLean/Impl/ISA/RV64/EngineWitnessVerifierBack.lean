import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierFilled

/-!
  # Returning the constructed verifier to the RV64 opcode

  Checked claims:
  * Either tag reaches the saved continuation at opcodeCheckSig +1728.
  * The two returned interface words agree with the parse result.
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

variable {y b c d : State}

/-- The committed result returns to opcodeCheckSig through the saved
link. A non-nil interface preserves the exact two parser words. -/
def Constructed (b d : State) : Prop :=
  Returns permissions b (· = d) ∧
  ConstructorBack false (verifierResult b) verifierSP (b.regs 27) (b.regs 22) (b.regs 23) d

/-- The two local records and caller output both avoid the constructor's
return link. -/
theorem verifierResult_link (b : State) :
    readLE (verifierResult b) verifierSP 8 = readLE b.mem verifierSP 8 :=
  (verifierResult_framed b _ _ (separate (by decide) (by decide) (by decide))).trans
    (verifierLocal_framed b _ _ (separate (by decide) (by decide) (by decide)))

/-- The cleared output is returned directly on failure. Success first
installs the verifier tag and all fourteen fields. -/
theorem Emptied.returns (blank : Emptied b c) (code : ConstructorCode b.mem)
    (saved : readLE b.mem verifierSP 8 = btcdRV64OpcodeCheckSigBase + 1728)
    (nil : b.regs 22 = 0 → b.regs 23 = 0) :
    ∃ d, Constructed b d := by
  have image := (code.result (verifierResult_framed b)).1
  have link := (verifierResult_link b).trans saved
  have read : DataAccess permissions.readable verifierSP 8 := ⟨by decide, readable (by decide)⟩
  by_cases ok : b.regs 22 = 0
  · obtain ⟨v, path, pc, mem, top, thread⟩ := blank.publish code ok
    rw [← mem] at image link
    have ret := verifierExit (w := false) image code.2.1 read link top true
    simp only [makerBase, ↓reduceIte, ← pc, thread] at ret
    obtain ⟨before, d, trace, op, step, result⟩ := ret
    refine ⟨d, ⟨before, d, (blank.trace.trans path).trans trace, op, step, rfl⟩, ?_⟩
    rw [mem] at result
    rw [ok, nil ok]
    exact result
  have mem : c.mem = verifierResult b := by rw [verifierResult, ite_eq_right ok, blank.mem]
  have pc := blank.pc
  rw [ite_eq_right ok] at pc
  rw [← mem] at image link
  have ret := verifierExit (w := false) image code.2.1 read link blank.stack.1 false
  simp only [makerBase, Bool.false_eq_true, ↓reduceIte, ← pc, blank.stack.2, blank.error.1,
    blank.error.2] at ret
  obtain ⟨before, d, trace, op, step, result⟩ := ret
  refine ⟨d, ⟨before, d, blank.trace.trans trace, op, step, rfl⟩, ?_⟩
  rw [mem] at result
  exact result

/-- Both parse results reach the opcode using the original constructor
call, protected parser frames, and the actual return instruction. -/
theorem VerifierRecord.constructWith (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y)
    (initial : ConstructorCode y.mem) :
    ∃ d, Constructed b d := by
  unfold ConstructorCode at initial
  have code := initial.after (recordKept back.frame)
  obtain ⟨pc, top, _, _, _, tag, obj⟩ := back.2
  obtain ⟨c, blank⟩ := emptyOutput code pc top
  apply blank.returns code
  · exact (back.frame _ _ (separate (by decide) (by decide) (by decide))).trans choice.links.2.1
  rw [tag, obj]
  split
  · exact fun _ => rfl
  intro bad
  exact (by decide : btcdRV64ErrorStringITabBase ≠ 0) bad |>.elim

/-- The clear-flag parser entry retains the loaded constructor code
at the record selection. -/
theorem VerifierRecord.construct (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    ∃ d, Constructed b d := by
  have initial := (entry.code (base := btcdRV64NewBaseSigVerifierBase)
    (bytes := btcdRV64NewBaseSigVerifier) 7 rfl).after run.start.1.kept
  rw [← run.regs.2.2.2.1, ← choice.mem] at initial
  exact back.constructWith choice initial

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
