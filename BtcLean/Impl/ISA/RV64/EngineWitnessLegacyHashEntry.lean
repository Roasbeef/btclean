import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyHash

/-!
  # The selected RV64 signing request

  Checked claims:
  * Both signature removal branches enter the same linked digest
    callee, preserving every byte of the selected script code.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {j s t : State}

/-- The four loads and JAL use the original base verifier and the
actual returned slice, before any response from calcSignatureHash. -/
theorem RemovalResult.enterHashWith {m : Memory}
    (result : RemovalResult h signature.data j s t)
    (site : LegacySite m i method j)
    (tx : TxFixture.BodyAt t.mem (window 0 + 8) i body)
    (code : SigningImages m) :
    ∃ u, LegacyHashAt m body i h signature.data method j t u := by
  have image := site.code.after result.kept
  have receiver := result.receiver.trans site.pointer
  have engine : readLE t.mem (checkSigSP + 440) 8 = window 0 :=
    (result.upper _ _ (by decide) (by decide) (separate (by decide) (by decide)
      (by decide))).trans site.engine
  have top := result.removed.caller.1
  obtain ⟨u, trace, pc, link, stack, g, mem, ptr, len, cap, kind, vm, idx⟩ :=
    callLegacyDigest (r := t.regs) image.1 image.2.1
      (by rw [top]; exact ⟨by decide, readable (by decide)⟩)
      ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
      ⟨by decide, readable (by decide)⟩ (by rw [top]; exact receiver) engine
  rw [← result.removed.pc] at trace
  have full := site.kept.trans result.kept
  have view := result.removed.view
  refine ⟨u, trace, pc, link, ⟨stack.trans top, g.trans result.removed.caller.2⟩,
    ⟨ptr, len, cap⟩, ⟨?_, vm, ?_⟩, mem, ?_, ?_, ?_,
    ⟨ptr.trans result.removed.pointer, len.trans result.removed.size.1,
      cap.trans result.removed.size.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kind, result.upper _ _ (by decide) (by decide) (separate (by decide)
      (by decide) (by decide)), site.hashType]
    simp
  · exact idx.trans ((result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans site.index)
  all_goals rw [mem]
  · rw [vm]; exact tx
  · rw [vm]; exact tx.outs.2.1
  · rw [ptr, len]; exact result.removed.program
  · exact view.guard
  · exact result.upper
  · exact full
  · exact view.code 6 rfl
  · exact code.after full
  exact view.equal

/-- The clear-flag fixture reaches the same legacy hash callee and inputs. -/
theorem RemovalResult.enterHash (result : RemovalResult h signature.data j s t)
    (site : LegacySite (verifierMemory body i input sig h) i method j)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig) (unlock : PushSequence sig [signature, key])
    (size : h.length = 20) :
    ∃ u, LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j t u := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  exact result.enterHashWith site
    (site.bodyAt result.upper result.kept bounds selected script unlock size)
    (signingInstalled valid fit unlock size input)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
