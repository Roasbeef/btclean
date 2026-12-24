import BtcLean.Impl.ISA.RV64.VerifyScriptAnswered
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPublishResult
import BtcLean.Impl.ISA.RV64.VerifyScriptLeave

/-!
  # The helper's return with a signature decision, for any script code

  The helper stores the checker's answer in the interpreter's frame,
  releases an external script code and returns success.

  Checked claims:
  * The store of the decision keeps every input of the helper.
  * The caller finds success, the decision byte and its old status word.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open Core.SequencePool (signatureBuffer)
open VerifySequencePool (permissions respond move)
open VerifySequenceFixture (access executable imageIndex kept)
open VerifyWitness (away sp allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash
open KeyHash.Bip66 (argument)
open ScriptDelete (Steps respondDelete resultBuffer reallocEntry resultObject)
open Verify (child)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap out : Memory} {array buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u v w : State} {n : Nat}
  {method : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- The store of the decision byte keeps every input of the helper. -/
theorem ScriptMemory.decision (h : ScriptMemory version script code signature key buffer ptr
    address array r m) (result : Bool) :
    ScriptMemory version script code signature key buffer ptr address array r
      (decisionMemory m result) := by
  have frame : Framed m (decisionMemory m result) (child sp + 202) 1 :=
    fun _ _ gap => gap.read_store ..
  have saved : CheckSaved r (decisionMemory m result) := by
    have old := h.saved
    simpa (disch := exact away (by decide)) only [CheckSaved, decisionMemory,
      DisjointRead.read_store] using old
  have store : SignatureStore (decisionMemory m result) signature key ptr address array :=
    h.store.after (fun i hi => frame _ _
      ((away (by decide) : DisjointRead (child sp + 202) 1 (sp + 56) 24).field i 8 hi))
      fun _ _ _ sep => frame _ _ (sep _ _ (kept (by decide)))
  have gap : DisjointRead (child sp + 202) 1 (heldData buffer code.length) code.length := by
    have limit := h.bound
    have here : (child sp + 202).toNat = 0x772a := rfl
    unfold heldData
    split
    · have : codeObject.toNat = 0x75a8 := rfl
      exact away (by omega)
    rcases h.place with eq | eq <;> subst eq
    · have : codeBuffer.toNat = 0x4700000 := rfl
      exact away (by omega)
    have : resultBuffer.toNat = 0x4800000 := rfl
    exact away (by omega)
  refine ⟨h.size, h.bound, h.place, saved, (frame _ _ (away (by decide))).trans h.guard,
    (frame _ _ (away (by decide))).trans h.versioned,
    (frame _ _ (away (by decide))).trans h.count,
    fun long => (frame _ _ (away (by decide))).trans (h.pointer long),
    h.bytes.after fun _ hi => frame.byte gap hi, store, h.image.after fun p hp => ?_⟩
  have one : DisjointRead (child sp + 202) 1 p 1 := by
    have here : (child sp + 202).toNat = 0x772a := rfl
    unfold staticByte at hp
    exact away (by omega)
  simpa [word] using frame.byte one (by decide : 0 < 1)

/-- The helper has returned success with its decision. -/
structure Decided (result : Bool) (r : Nat → Word) (s y t : State) : Prop where
  /-- The path from the checker's answer ends in a checked return. -/
  path : ∃ u, Steps y u ∧ Returns permissions u (· = t)
  /-- Control is at the caller's link. -/
  pc : t.pc = r 1
  /-- The caller's preserved registers have their old values. -/
  restored : GetOp.Restored r t.regs
  /-- The result register reports success. -/
  success : t.regs 10 = 1
  /-- The interpreter's frame holds the decision byte. -/
  decision : readLE t.mem (child sp + 202) 1 = if result then 1 else 0
  /-- Only the helper's frames, the signature's allocation and the decision have changed. -/
  writes : ∀ a k, DisjointRead 0x7000 1632 a k → DisjointRead signatureBuffer 784 a k →
    DisjointRead (child sp + 202) 1 a k → readLE t.mem a k = readLE s.mem a k

omit supplied room in
/-- The caller's status word is as it was. -/
theorem Decided.status (h : Decided result r s y t) :
    readLE t.mem 0x4000 4 = readLE s.mem 0x4000 4 :=
  h.writes _ _ (away (by decide)) (away (by decide)) (away (by decide))

omit supplied room in
/-- NULLFAIL is clear in every consensus word supplied to the helper. -/
theorem noNullFail (f : Flags) : argument f >>> 14 &&& 1 = 0 := by
  cases f
  decide +revert +kernel

/-- Every answer of the checker leads to the caller with that decision. -/
theorem Answered.finish (h : Answered flags script code signature key buffer ptr address array r
    result s y) (top : r 2 = child sp) (even : r 1 &&& ~~~1 = r 1)
    (fixed : GlobalRegs r s.regs) : ∃ t, Decided result r s y t := by
  have loaded := h.memory.image.mapped h.memory.size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨a, store, pc₁, ok, stack, cell, gp, tp, mem⟩ :=
    publishResultWith result (noNullFail flags) loaded ex h.args h.one h.value
  rw [← h.pc] at store
  have after := mem.symm ▸ h.memory.decision result
  obtain ⟨b, test, sized⟩ := sizeTest (store.mapped loaded ex.2) ex stack after.bound after.count
  rw [← pc₁] at test
  rw [ok] at sized
  obtain ⟨t, left⟩ := after.leave test sized top even stack cell
    ((fixed.trans h.globals).trans ⟨gp, tp⟩)
  obtain ⟨u, steps, ret⟩ := left.path
  have same : t.mem = decisionMemory y.mem result := left.mem.trans mem
  refine ⟨t, ⟨u, (Steps.checked store).trans steps, ret⟩, left.pc, left.restored, left.value,
    ?_, ?_⟩
  · rw [same]
    cases result <;> simp [decisionMemory, readLE, storeLE]
  intro a k low buf byte
  rw [same]
  exact (byte.read_store ..).trans (h.confined a k low buf)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
