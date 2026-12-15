import BtcLean.Impl.ISA.RV64.EngineWitnessClassifyRequest

/-!
  # An RV64 errors.As service for the leaf parse error

  This external service is specific to the linked *errors.errorString
  and the concrete txscript.Error destination. The leaf has neither
  a custom As method nor an unwrap edge. The service only compares
  the two runtime concrete type pointers on these requests.

  Checked claims:
  * The mapped descriptors force distinct types on this actual request.
  * Each scratch choice returns zero with four caller-visible spills.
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

/-- The classifier spills the two interfaces into its caller's argument area. -/
def classArgs (q : State) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 q.mem
    (q.regs 2 + 8) (q.regs 10)) (q.regs 2 + 16) (q.regs 11))
    (q.regs 2 + 24) (q.regs 12)) (q.regs 2 + 32) (q.regs 13)

/-- The source itab supplies the concrete source type. The pointer
descriptor supplies the concrete destination type. -/
def classBit (q : State) : Word :=
  if readLE q.mem (q.regs 10 + 8) 8 = readLE q.mem (q.regs 12 + 48) 8 then 1 else 0

/-- Only the linked parse-error object and the supplied fresh
script-error target are eligible for this external response. -/
def classReply (scratch : Memory) (q : State) : Option State :=
  if q.pc = btcdRV64ErrorsAsBase ∧ q.regs 1 = btcdRV64OpcodeCheckSigBase + 2016 ∧
      q.regs 2 = checkSigSP ∧ q.regs 27 = 0x6000 ∧
      (readLE q.mem (q.regs 27 + 16) 8).toNat < (q.regs 2 - 24).toNat ∧
      q.regs 10 = btcdRV64ErrorStringITabBase ∧ q.regs 11 = btcdRV64ECDSAParseErrorBase ∧
      q.regs 12 = btcdRV64ScriptErrorPointerTypeBase ∧ q.regs 13 = issuePtr then
    some (resume q (classBit q) (issueStack scratch (classArgs q)))
  else none

variable {q : State}

/-- The two type words read through the received arguments are distinct. -/
theorem ClassifyCall.bit (call : ClassifyCall v q) : classBit q = 0 := by
  rw [classBit, call.args.1, call.args.2.2.1, call.code.info.element,
    ite_eq_right call.code.info.different]

/-- The classifier returns zero for this pair of pinned types,
regardless of the private stack contents. -/
theorem ClassifyCall.reply (call : ClassifyCall v q) (scratch : Memory) :
    classReply scratch q = some (resume q 0 (issueStack scratch (classArgs q))) := by
  obtain ⟨pc, link, top, g⟩ := call.site
  rw [classReply, call.bit]
  exact ite_eq_left ⟨pc, link, top, g, by rw [call.guard, top]; decide, call.args⟩

/-- The incoming source pair and target pair occupy the four actual
argument slots even after arbitrary service stack writes. -/
theorem ClassifyCall.spills (call : ClassifyCall v q) (scratch : Memory) :
    let m := issueStack scratch (classArgs q)
    readLE m (checkSigSP + 8) 8 = q.regs 10 ∧
    readLE m (checkSigSP + 16) 8 = q.regs 11 ∧
    readLE m (checkSigSP + 24) 8 = q.regs 12 ∧
    readLE m (checkSigSP + 32) 8 = q.regs 13 := by
  have frame := issueStack_frame scratch (classArgs q)
  unfold Framed at frame
  dsimp only
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  simp only [classArgs, call.site.2.2.1]
  constructor
  · rw [DisjointRead.read_store (DisjointRead.atOffsets checkSigSP (by decide)),
      DisjointRead.read_store (DisjointRead.atOffsets checkSigSP (by decide)),
      DisjointRead.read_store (DisjointRead.atOffsets checkSigSP (by decide)), Scan.read_eight]
  constructor
  · rw [DisjointRead.read_store (DisjointRead.atOffsets checkSigSP (by decide)),
      DisjointRead.read_store (DisjointRead.atOffsets checkSigSP (by decide)), Scan.read_eight]
  constructor
  · rw [DisjointRead.read_store (DisjointRead.atOffsets checkSigSP (by decide)), Scan.read_eight]
  exact Scan.read_eight ..

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
