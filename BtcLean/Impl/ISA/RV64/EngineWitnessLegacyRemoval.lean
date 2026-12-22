import BtcLean.Impl.ISA.RV64.EngineWitnessRemovalFrame

/-!
  # The mapped RV64 removal call on the selected input

  Checked claims:
  * All prior primitive outcomes preserve the script and full
    signature through the actual removeSignature call.
  * The live program and signature yield the same script code
    as the independent P2PKH signing rule.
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

variable {y b d z r x j : State}

/-- The selected base-method invocation reaches the removal
helper with both operands, three saved links and the live code. -/
theorem LegacyMethod.removalWith (call : LegacyMethod r x)
    (start : SigVerifierCall z r) (arg : ActiveVerifier r.mem (r.regs 10) t method)
    (sigBytes : ParserSlice m t.mem (t.regs 13) (t.regs 14) signature.data)
    (capacity : (t.regs 14).toNat ≤ (t.regs 15).toNat)
    (before : ∀ k (hk : k < (Script.payToPubKeyHashScript h).length),
      r.mem (0x9000 + word k) = (Script.payToPubKeyHashScript h)[k].toBitVec)
    (kept : Core.Heap.Preserved live old 296 m r.mem)
    (images : Segment.Installed m legacyImages) (size : h.length = 20) :
    ∃ j, RemovalCall m h signature t x j := by
  have obj := call.receiver.trans (congrArg (· + 8) start.2.2.2.2.1)
  obtain ⟨j, trace, pc, link, stack, g, stored, script, raw⟩ :=
    callRemoval (sp := removalSP) (r := x.regs) call.code.1 call.code.2.1
      (by rw [call.thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [call.thread, call.stack, call.guard]; decide) (call.stack.trans (by decide))
      (writable (by decide) (by decide)) (by decide)
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (by rw [obj]; exact readable (by decide)) (by rw [obj]; decide)
      (by rw [obj]; exact separate (by decide) (by decide) (by decide))
  rw [← call.pc] at trace
  obtain ⟨pk, original⟩ := call.arguments start arg script raw
  obtain ⟨handler, wrapper, saved⟩ := call.saved stored
  have frame : Framed x.mem j.mem removalSP 176 := by rw [stored]; exact removalSetup_frame
  have held : Core.Heap.Preserved live old 296 x.mem j.mem :=
    fun _ _ h gap => frame _ _ (outside (by decide) (by decide) h gap)
  have keep := call.kept.trans held
  have prior := kept.trans keep
  refine ⟨j, trace, pc, link, stack, g.trans call.thread, stored,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans call.guard,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans call.dispatch,
    handler, wrapper, saved, pk, ?_, original, ?_, ?_, ?_⟩
  · intro k hk
    rw [pk.1]
    have small := hk.trans_eq (keyHashLength size)
    exact (keep.byte (high (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
      small).trans (before k hk)
  · rw [original.1, original.2.1]
    exact ⟨sigBytes.1, sigBytes.2.1, sigBytes.2.1.after prior,
      sigBytes.2.2.2⟩
  · rw [original.2.1, original.2.2]
    exact capacity
  intro addr bytes k idx
  exact (legacyCode images k idx).after prior

/-- The clear-flag verifier fixture reaches the same signature removal call. -/
theorem LegacyMethod.removal (call : LegacyMethod r x)
    (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t v w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key a s t)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : z.regs 13 = 0) :
    ∃ j, RemovalCall (verifierMemory body i input sig h) h signature t x j := by
  obtain ⟨start, arg⟩ := route.receiver copy built back run ok
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  refine call.removalWith start arg entry.sigBytes ?_ ?_ ?_
    (legacyInstalled valid fit unlock size input) size
  · obtain ⟨_, _, _, _, _, _, _, cap⟩ := entry.path.args
    rw [entry.sigBytes.1, cap, entry.receiver.context.call.signatureWords.2.2]
    exact unlock.signatureSpace
  · have addr : readLE r.mem (r.regs 10 + 88) 8 = 0x9000 := by
      simpa only [show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x]
        using arg.2.2.2.2.2.1.1
    have before := route.program copy built back choice run entry size ok
    rwa [addr] at before
  exact ((entry.kept.trans (built.kept back choice run)).trans copy.kept).trans route.kept

/-- The script and complete signature measured at the helper entry
determine the exact legacy script code, before running the helper. -/
theorem RemovalCall.codeOfInputs (step : RemovalCall m h signature t x j)
    (size : h.length = 20) :
    Script.findAndDelete (ShaReply.argument j.mem (j.regs 10) (j.regs 11))
        (Script.pushEncoding (ShaReply.argument j.mem (j.regs 13) (j.regs 14))) =
      keyHashCode h signature.data := by
  have len : j.regs 11 = word (Script.payToPubKeyHashScript h).length := by
    rw [keyHashLength size, step.program.2.1]
    rfl
  rw [ShaReply.reads len (by rw [keyHashLength size]; decide) step.bytes,
    ShaReply.reads step.input.1 (by exact step.input.2.1.limit.trans_le (by decide))
      step.input.2.2.1, findAndDelete_keyHashCode size]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
