import BtcLean.Impl.ISA.RV64.ExecuteParserSaved
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierReceiver

/-!
  # The selected RV64 parser call chain

  Checked claims:
  * The checked constructor and parser calls retain all three links.
  * The original slices and engine reach the byte parser together,
    with their seven spill words.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

variable {body : TxBody} {input : TxIn}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The constructor reserves 288 bytes below opcodeCheckSig. -/
def verifierSP : Word := checkSigSP - 288

/-- The signature and key parser is called after another 176 bytes. -/
def parserSP : Word := verifierSP - 176

/-- Both calls run on the actual selected engine and input. -/
structure ParserPath (s out : State) : Prop where
  /-- The constructor reaches parseBaseSigVerifier, then parseBaseSigAndPubkey. -/
  trace : ∃ t, CheckedTrace permissions s t ∧ t.pc = btcdRV64ParseBaseSigVerifierBase ∧
    t.regs 1 = btcdRV64NewBaseSigVerifierBase + 132 ∧ CheckedTrace permissions t out
  /-- The next instruction is at the linked signature and key parser. -/
  pc : out.pc = btcdRV64ParseBaseSigAndPubkeyBase
  /-- The byte parser sees its caller, the constructor and opcodeCheckSig links. -/
  links : out.regs 1 = btcdRV64ParseBaseSigVerifierBase + 134 ∧
    readLE out.mem (parserSP + 0) 8 = btcdRV64NewBaseSigVerifierBase + 132 ∧
    readLE out.mem (parserSP + 176) 8 = btcdRV64OpcodeCheckSigBase + 1728 ∧
    readLE out.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760
  /-- The stack and goroutine registers are fixed. -/
  regs : out.regs 2 = parserSP ∧ out.regs 27 = 0x6000
  /-- Both slices and the engine are passed unchanged. -/
  args : VerifierArgs s.regs out.regs
  /-- All seven arguments are saved. -/
  saved : ParserSaved out.mem parserSP out.regs
  /-- The constructor saves both pointers above its output. -/
  pointers : readLE out.mem (verifierSP + 584) 8 = s.regs 10 ∧
    readLE out.mem (verifierSP + 608) 8 = s.regs 13
  /-- Only the two frames and the measured caller slots may have changed. -/
  frame : Framed s.mem out.mem parserSP 792

/-- Saving the signature and preparing the result preserve opcodeCheckSig's
incoming dispatch link. -/
theorem BaseVerifier.savedLink (run : BaseVerifier sig signature key a s) :
    readLE s.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 := by
  obtain ⟨t, _, _, popped, ready, init, _, mem⟩ := run.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heap⟩ := ready
  rw [mem, init.2.2.2 _ _ (separate (by decide) (by decide) (by decide)), heap]
  exact (signatureSaved_framed t.mem checkSigSP _ _ _ _ _
    (separate (by decide) (by decide) (by decide))).trans popped.saved.2.2.2.2.2

/-- Both checked prologues and linked calls reach the byte parser on
the selected receiver. No signature encoding has been tested yet. -/
theorem BaseVerifier.invokeParser (run : BaseVerifier sig signature key a s)
    (code : Loaded live old s.mem btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier
      (TextAccess permissions btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size))
    (parser : Loaded live old s.mem btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier
      (TextAccess permissions btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size))
    (initialGuard : readLE s.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ out, ParserPath s out := by
  have reg := run.stack
  obtain ⟨t, path, pc, link, top, ⟨g, vm, k, len, cap, sigs⟩, frame, saved, key, sig, outer⟩ :=
    callParser (w := false) (r := s.regs) (sp := verifierSP) code.1 code.2.1
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) reg.1
      (by rw [reg.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [reg.2, initialGuard]; decide)
  dsimp only [makerBase] at path link
  rw [← run.pc] at path
  have guard := (frame _ _ (separate (by decide) (by decide) (by decide))).trans initialGuard
  have thread := g.trans reg.2
  obtain ⟨u, trace, call, next, sp, ⟨tls, e, ptr, n, c, tail⟩, keep, args, here, prev⟩ :=
    callValueParser (r := t.regs) (sp := parserSP)
      (frame.mapped (separate (by decide) (by decide) (by decide)) parser.1) parser.2.1
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread, guard]; decide)
  rw [← pc] at trace
  refine ⟨u, ⟨t, path, pc, link, trace⟩, call, ⟨next, here.trans link,
    prev.trans (saved.trans run.link), ?_⟩, ⟨sp, tls.trans thread⟩,
    ⟨tls.trans g, e.trans vm, ptr.trans k, n.trans len, c.trans cap, sigs.trans tail⟩,
    args, ⟨?_, ?_⟩, ?_⟩
  · exact (keep _ _ (separate (by decide) (by decide) (by decide))).trans
      (outer.trans run.savedLink)
  · exact (keep _ _ (separate (by decide) (by decide) (by decide))).trans key
  · exact (keep _ _ (separate (by decide) (by decide) (by decide))).trans sig
  intro x n gap
  exact (keep _ _ (gap.storeField 0 240 (by decide))).trans
    (frame _ _ (gap.storeField 176 616 (by decide)))

/-- The original verifier context supplies both executable images and the guard. -/
theorem VerifierContext.invoke (ctx : VerifierContext body i sig h signature key a s) :
    ∃ out, ParserPath s out :=
  ctx.call.invokeParser ctx.constructorImage (ctx.code 6 rfl) ctx.guard

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
