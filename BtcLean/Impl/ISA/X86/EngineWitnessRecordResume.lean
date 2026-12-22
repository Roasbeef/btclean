import BtcLean.Impl.ISA.X86.EngineWitnessRecordArm

/-!
  # The checked x86-64 parser return and argument storage

  Checked claims:
  * Both checked branches preserve the caller's saved frame and forward
    the parser's interface, with a nil data word on success.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 512

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b : State}


/-- The enclosing parser forwards a non-nil error pair or returns
two nil words on success. -/
private theorem pair {tag ptr ax bx : Word}
    (a : ax = if decide (tag = 0) then 0 else tag)
    (d : bx = if decide (tag = 0) then 0 else ptr) :
    ax = tag ∧ bx = if tag = 0 then 0 else ptr := by
  by_cases ok : tag = 0
  · rw [ite_eq_left (decide_eq_true ok)] at a d
    rw [ite_eq_left ok]
    exact ⟨a.trans ok.symm, d⟩
  have neg : decide (tag = 0) ≠ true := fun test => ok (of_decide_eq_true test)
  rw [ite_eq_right neg] at a d
  rw [ite_eq_right ok]
  exact ⟨a, d⟩

/-- The enclosing parser returns at its actual link. The interface
tag selects the exact writes from the reached register file. -/
theorem VerifierSelected.resumeWith {start : State}
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (path : ParserPath v out)
    (base : BaseCall permissions checkFrame (window 0) start v)
    (code : Loaded live old y.mem btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier
      (UserSpan permissions.executable btcdAMD64ParseBaseSigVerifierBase
        btcdAMD64ParseBaseSigVerifier.size)) :
    ∃ b, Returns permissions y (· = b) ∧
      b.pc = btcdAMD64NewBaseSigVerifierBase + 143 ∧
      b.regs 4 = parserFrame + 80 ∧ b.regs 5 = parserFrame + 472 ∧
      b.regs 14 = 0x6000 ∧ b.fsBase = out.fsBase ∧ b.regs 46 = 0 ∧ b.regs 47 = 0 ∧
      b.mem = recordResult y.mem parserFrame y.regs (decide (y.regs 3 = 0)) ∧
      b.regs 0 = y.regs 3 ∧ b.regs 3 = if y.regs 3 = 0 then 0 else y.regs 1 := by
  obtain ⟨bp, link, _, _, lo, hi, thread, tls⟩ := choice.callerWith run path base
  obtain ⟨b, ret, done, stack, frame, g, base, low, high, heap, tag, data⟩ :=
    parseBaseResult (p := permissions) (sp := parserFrame) (s := y) (decide (y.regs 3 = 0))
      code.1 code.2.1 choice.location choice.frame.1 resultAccess.1 resultAccess.2 lo hi link
  exact ⟨b, ret, done, stack, frame.trans bp, g.trans thread, base.trans tls, low, high, heap,
    pair (tag := y.regs 3) (ptr := y.regs 1) tag data⟩

/-- The clear-flag parser entry supplies the links and loaded return code. -/
theorem VerifierSelected.resume
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    ∃ b, Returns permissions y (· = b) ∧
      b.pc = btcdAMD64NewBaseSigVerifierBase + 143 ∧
      b.regs 4 = parserFrame + 80 ∧ b.regs 5 = parserFrame + 472 ∧
      b.regs 14 = 0x6000 ∧ b.fsBase = out.fsBase ∧ b.regs 46 = 0 ∧ b.regs 47 = 0 ∧
      b.mem = recordResult y.mem parserFrame y.regs (decide (y.regs 3 = 0)) ∧
      b.regs 0 = y.regs 3 ∧ b.regs 3 = if y.regs 3 = 0 then 0 else y.regs 1 := by
  obtain ⟨_, _, base⟩ := entry.context.call.path
  exact choice.resumeWith run entry.path base (choice.loaded run entry)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
