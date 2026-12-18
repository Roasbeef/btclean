import SailExecuteKeyParseMethod

/-!
  # The linked call with the original signature prefix

  The final byte selects the signing mode. All preceding bytes
  remain in the shortened slice that reaches the helper.

  Checked claims:
  * Both models reach the signature encoding helper with the
    same saved method byte and shortened argument.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (permissions separate writable)
open PushFixture (ram ordinary below)
open Execute (EncodingCall callEncoding)
open EngineWitness.KeyHash (ParserEntry encodingSP)

set_option maxRecDepth 65536

variable {m : Memory} {body : TxBody} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {a s t : State}

/-- The value parser provides every instruction byte on this
segment, including the final call. -/
abbrev ValueSteps (s t : State) : Prop :=
  Relation.ReflTransGen (PairedIn ram
    (singleImageFamily btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey)) s t

/-- The actual final byte is extracted before passing the shortened
slice to the linked encoding helper, with the same two endpoints
for the checked call and its paired steps. -/
theorem encodingCall (entry : ParserEntry m body i sig h signature key a s t) :
    ∃ (method : UInt8) (u : State), signature.data.getLast? = some method ∧
      EncodingCall permissions encodingSP method t u ∧ ValueSteps t u := by
  obtain ⟨method, last, _, data, gap⟩ := entry.sigBytes.method
  have code := entry.code (base := btcdRV64ParseBaseSigAndPubkeyBase)
    (bytes := btcdRV64ParseBaseSigAndPubkey) 5 rfl
  obtain ⟨top, thread⟩ := entry.path.regs
  obtain ⟨u, call⟩ :=
    callEncoding (p := parseValuesText) (sp := encodingSP) code.1 (restricted code.2.1)
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [thread]; exact ⟨by decide, below (by decide)⟩)
      (by rw [thread, entry.guard]; decide)
      entry.path.pc entry.sigBytes.lastOffset.2 (methodAccess entry) data gap
      (by rw [entry.engine]; exact ⟨by decide, heapRead (by decide) (by decide)⟩)
      (by simpa using entry.flags)
      (by rw [entry.engine]; exact separate (by decide) (by decide) (by decide))
  have sail := oneSegment parseValuesFetches ordinary code.2.1 code.1 call.trace
    (by rw [call.pc]; decide)
  exact ⟨method, u, last, ⟨call.trace.mono (textAllowed _ _), call.pc, call.link,
    call.stack, call.thread, call.engine, call.slice, call.memory⟩, sail⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.encodingCall

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
