import BtcLean.Impl.ISA.X86.EngineWitnessClassifyRequest

/-!
  # The x86-64 classification service

  This external errors.As model covers only the non-wrapping
  *errors.errorString received here and the concrete txscript.Error
  target. It compares the actual type words and gives the service its
  own lower stack. It assumes no behavior for other error classes.

  Checked claims:
  * The two measured type words differ, so this request returns zero.
  * The four actual arguments remain in the caller's spill slots.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The classifier spills the two interfaces into its caller's argument area. -/
def classArgs (q : State) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 q.mem
    (q.regs 4 + 8) (q.regs 0)) (q.regs 4 + 16) (q.regs 3))
    (q.regs 4 + 24) (q.regs 1)) (q.regs 4 + 32) (q.regs 7)

/-- The source itab supplies the concrete source type. The pointer
descriptor supplies the concrete destination type. -/
def classBit (q : State) : Word :=
  if readLE q.mem (q.regs 0 + 8) 8 = readLE q.mem (q.regs 1 + 48) 8 then 1 else 0

/-- Only the linked parse-error object and the supplied fresh
script-error target are eligible for this external response. -/
def classReply (scratch : Memory) (q : State) : Option State :=
  if q.pc = btcdAMD64ErrorsAsBase ∧
      readLE q.mem (q.regs 4) 8 = btcdAMD64OpcodeCheckSigBase + 2277 ∧
      q.regs 4 = issueSP ∧ q.regs 14 = 0x6000 ∧
      (readLE q.mem (q.regs 14 + 16) 8).toNat < (q.regs 4 - 16).toNat ∧
      q.regs 0 = btcdAMD64ErrorStringITabBase ∧ q.regs 3 = btcdAMD64ECDSAParseErrorBase ∧
      q.regs 1 = btcdAMD64ScriptErrorPointerTypeBase ∧ q.regs 7 = issuePtr then
    some (resume q (classBit q) (clobber (classArgs q) scratch (q.regs 4)))
  else none

/-- The two type words read through the received arguments are distinct. -/
theorem ClassifyCall.bit (call : ClassifyCall v q) : classBit q = 0 := by
  rw [classBit, call.args.1, call.args.2.2.1, call.code.info.element,
    ite_eq_right call.code.info.different]

/-- The classifier returns zero for this pair of pinned types,
regardless of the private stack contents. -/
theorem ClassifyCall.reply (call : ClassifyCall v q) (scratch : Memory) :
    classReply scratch q = some (resume q 0 (clobber (classArgs q) scratch (q.regs 4))) := by
  obtain ⟨pc, link, top, g⟩ := call.site
  rw [classReply, call.bit]
  exact ite_eq_left ⟨pc, link, top, g, by rw [call.guard, top]; decide, call.args⟩

/-- The incoming source pair and target pair occupy the four actual
argument slots even after arbitrary service stack writes. -/
theorem ClassifyCall.spills (call : ClassifyCall v q) (scratch : Memory) :
    let m := clobber (classArgs q) scratch (q.regs 4)
    readLE m (issueSP + 8) 8 = q.regs 0 ∧
    readLE m (issueSP + 16) 8 = q.regs 3 ∧
    readLE m (issueSP + 24) 8 = q.regs 1 ∧
    readLE m (issueSP + 32) 8 = q.regs 7 := by
  dsimp only
  rw [call.site.2.2.1]
  have frame := clobber_frame (classArgs q) scratch issueSP
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [classArgs, call.site.2.2.1, DisjointRead.read_store, readLE_store64, and_self]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
