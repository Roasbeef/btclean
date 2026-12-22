import BtcLean.Impl.ISA.RV64.EngineWitnessEmptyCall
import BtcLean.Impl.ISA.RV64.ExecutePolicyReturn

/-!
  # The RV64 checked key return for an empty signature

  The key check reads the original consensus word at the engine.
  This call has its own frame and link, outside the signature parser.

  Checked claims:
  * The tested mask is clear and the linked helper returns nil.
  * The handler's saved receiver and return link survive the check.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {sig h : List UInt8} {key : Script.Token} {m heap : Memory}
  {a s t u v w e f z : State} {i count : Nat} {flags : Script.Flags}

/-- The helper executes its own return and restores the CHECKSIG frame. -/
def EmptyEncodingBack (t e : State) : Prop :=
  Returns permissions t (· = e) ∧
    PolicyBack (policySpills t.mem (checkSigSP + (-48)) (t.regs 1) (t.regs 11))
      (checkSigSP + (-48)) (t.regs 1) (t.regs 27) e

/-- At a direct call after OP_0 the checked key method reads the
original consensus word and returns nil for every allowed flag combination. -/
theorem EmptyEncodingCall.returns
    (call : EmptyEncodingCall sig key s t)
    (pops : CheckSigPopped sig ⟨0, []⟩ key a s)
    (code : CheckSigCode a.mem)
    (text : Loaded live old a.mem btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding
      (TextAccess permissions btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding.size))
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags) :
    ∃ e, EmptyEncodingBack t e := by
  have spill : Framed s.mem t.mem (checkSigSP + 360) 64 := by
    rw [call.memory]
    exact signatureSaved_framed _ _ _ _ _
  have keep := (SigLocals.frame spill (by decide) (by decide)).retained
  have guard : readLE t.mem (0x6000 + 16) 8 = 0x7000 := by
    rw [spill _ _ (separate (by decide) (by decide) (by decide)),
      pops.read (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide)), code.guard]
  have image := text.after (pops.kept.trans keep.kept)
  have site : PolicySite btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding :=
    .inr ⟨rfl, rfl⟩
  obtain ⟨before, after, trace, decoded, step, back⟩ :=
    site.returnsWith (bits := btcdFlagArgument flags) (sp := checkSigSP + (-48))
      call.pc image.1 image.2.1
      (outside (by decide) (by decide) image.2.2.1 image.2.2.2)
      (writable (by decide) (by decide)) (by decide)
      (by rw [BitVec.add_assoc]; simpa using call.frame.1)
      (by rw [call.frame.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [call.frame.2, guard]; decide)
      (by rw [call.args.1]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [call.args.1, keep.read _ _ (by decide) (by decide)]; simpa using wordAt)
      (by rw [call.args.1]; exact separate (by decide) (by decide) (by decide))
      (btcdFlagArgument_skipKey flags).1 (by rw [call.link]; decide)
      ⟨by decide, readable (by decide)⟩
  exact ⟨after, ⟨before, after, trace, decoded, step, rfl⟩, back⟩

/-- The key checker and signature spills preserve the original VM,
dispatcher link and all reads beyond the handler's scratch space. -/
theorem EmptyEncodingCall.held (call : EmptyEncodingCall sig key s t)
    (pops : CheckSigPopped sig ⟨0, []⟩ key a s) (back : EmptyEncodingBack t e) :
    SigRetained s.mem e.mem ∧ readLE e.mem (checkSigSP + 1096) 8 = window 0 ∧
    readLE e.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 := by
  have spill : Framed s.mem t.mem (checkSigSP + 360) 64 := by
    rw [call.memory]
    exact signatureSaved_framed _ _ _ _ _
  have check : Framed t.mem e.mem (checkSigSP + (-48)) 72 := by
    rw [back.2.2.2.2.1]
    exact Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  have keep := ((SigLocals.frame spill (by decide) (by decide)).trans
    (.frame check (by decide) (by decide))).retained
  refine ⟨keep, (keep.read _ _ (by decide) (by decide)).trans pops.saved.2.2.2.1, ?_⟩
  rw [back.2.2.2.2.1, policySpills,
    (separate (by decide) (by decide) (by decide)).read_store,
    (separate (by decide) (by decide) (by decide)).read_store,
    spill _ _ (separate (by decide) (by decide) (by decide))]
  exact pops.saved.2.2.2.2.2

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
