import SailExecuteKeyParseText

/-!
  # The two linked parser calls

  Keep the intermediate entry and its return address. The next
  call must use the frame and receiver of that same entry.

  Checked claims:
  * Both checked prologues and calls retire in Sail on the way
    to the key and signature parser.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram ordinary below)
open EngineWitness (separate writable)
open Execute (callParser callValueParser)
open EngineWitness.KeyHash (VerifierContext ParserPath verifierSP parserSP)

set_option maxRecDepth 65536

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token} {body : TxBody}
  {a s : State}

/-- The two checked parser calls meet at the exact linked entry
with the constructor return address in x1. -/
def ParserCalls (s out : State) : Prop :=
  ∃ t, t.pc = btcdRV64ParseBaseSigVerifierBase ∧
    t.regs 1 = btcdRV64NewBaseSigVerifierBase + 132 ∧
    Relation.ReflTransGen
      (PairedIn ram (singleImageFamily btcdRV64NewBaseSigVerifierBase
        btcdRV64NewBaseSigVerifier)) s t ∧
    Relation.ReflTransGen
      (PairedIn ram (singleImageFamily btcdRV64ParseBaseSigVerifierBase
        btcdRV64ParseBaseSigVerifier)) t out

/-- The actual receiver enters both parser calls with its arguments
and frame intact. Each segment uses its own checked text. -/
theorem parserCalls (ctx : VerifierContext body i sig h signature key a s) :
    ∃ out, ParserPath s out ∧ ParserCalls s out := by
  have code := ctx.constructorImage
  have reg := ctx.call.stack
  obtain ⟨t, path, pc, link, top, ⟨g, vm, k, len, cap, sigs⟩, frame, saved,
    key, sig, outer⟩ :=
    callParser (p := newVerifierText) (r := s.regs) (sp := verifierSP)
      code.1 (restricted code.2.1)
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) reg.1
      (by rw [reg.2]; exact ⟨by decide, below (by decide)⟩)
      (by rw [reg.2, ctx.guard]; decide)
  rw [← ctx.call.pc] at path
  have parser := ctx.code (base := btcdRV64ParseBaseSigVerifierBase)
    (bytes := btcdRV64ParseBaseSigVerifier) 6 rfl
  have guard := (frame _ _ (separate (by decide) (by decide) (by decide))).trans ctx.guard
  have thread := g.trans reg.2
  have image := frame.mapped (separate (by decide) (by decide) (by decide)) parser.1
  obtain ⟨u, trace, call, next, sp, ⟨tls, e, ptr, n, c, tail⟩, keep, args, here, prev⟩ :=
    callValueParser (p := parseVerifierText) (r := t.regs) (sp := parserSP)
      image (restricted parser.2.1)
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [thread]; exact ⟨by decide, below (by decide)⟩)
      (by rw [thread, guard]; decide)
  rw [← pc] at trace
  have start := oneSegment newVerifierFetches ordinary code.2.1 code.1 path (by rw [pc]; decide)
  have step := oneSegment parseVerifierFetches ordinary parser.2.1 image trace
    (by rw [call]; decide)
  refine ⟨u, ⟨⟨t, path.mono (textAllowed _ _), pc, link, trace.mono (textAllowed _ _)⟩,
    call, ⟨next, here.trans link,
    prev.trans (saved.trans ctx.call.link), ?_⟩, ⟨sp, tls.trans thread⟩,
    ⟨tls.trans g, e.trans vm, ptr.trans k, n.trans len, c.trans cap, sigs.trans tail⟩,
    args, ⟨?_, ?_⟩, ?_⟩, t, pc, link, start, step⟩
  · exact (keep _ _ (separate (by decide) (by decide) (by decide))).trans
      (outer.trans ctx.call.savedLink)
  · exact (keep _ _ (separate (by decide) (by decide) (by decide))).trans key
  · exact (keep _ _ (separate (by decide) (by decide) (by decide))).trans sig
  intro x n gap
  exact (keep _ _ (gap.storeField 0 240 (by decide))).trans
    (frame _ _ (gap.storeField 176 616 (by decide)))

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.parserCalls

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
