import BtcLean.Impl.ISA.RV64.EngineWitnessDerReturn
import BtcLean.Impl.ISA.RV64.ExecuteDerParser
import BtcLean.Impl.ISA.Spend.DerFrame

/-!
  # The RV64 failed DER parser continuation

  The checked error is returned before any public-key or signature
  parser service is entered. In particular the script-error interface
  stays separate from the parser's generic failure interface.

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * The parser resumes through the link it received from its caller.
  * It returns the original boxed error and keeps all higher frames.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open DerFailure
open Scan (Framed)

variable {fault : DerFailure} {c back y w : State} {scratch : Memory}

/-- The checker's stack and conversion object are the only writable
ranges on the exceptional path to the parser. -/
theorem DerReturned.frame (result : DerReturned fault scratch u z c back y) :
    DerFrame u.mem y.mem (policySP + 72) := by
  have first : Framed u.mem z.mem policySP 72 := by
    rw [result.run.spills]
    exact policyFrame_spills.1
  have left := DerFrame.stack (limit := policySP + 72) first (by decide) (by decide)
  have right := DerFrame.stack (limit := policySP + 72) result.reply.box.frame
    (by decide) (by decide)
  rw [result.memory]
  refine (left.trans right).trans ?_
  intro x n gap boxed
  exact result.reply.read x n (fun j hj => Nat.le_trans (by decide) (gap j hj))
    (DerFrame.slotGap gap (by decide) (by decide))
    (DerFrame.slotGap gap (by decide) (by decide)) boxed

/-- The frame above the parser arguments survives the checker
return and the conversion service. -/
theorem DerReturned.callerWithFrame (result : DerReturned fault scratch u z c back y)
    (entry : SignatureEncodingFrame m flags i signature t u method) :
    DerFrame t.mem y.mem (parserSP + 64) :=
  (DerFrame.stack entry.call.frame (by decide) (by decide)).trans
    (result.frame.extend (by decide))

/-- Both checked segments and the conversion preserve the parser
caller's memory above its argument area. -/
theorem DerReturned.caller (result : DerReturned fault scratch u z c back y)
    (entry : EncodingRequest m flags i signature key t u method) :
    DerFrame t.mem y.mem (parserSP + 64) :=
  result.callerWithFrame entry.signatureFrame

/-- The value parser forwards the same non-nil error and nil method
through its actual return to parseBaseSigVerifier. -/
structure DerParsed (t y w : State) : Prop where
  /-- The parser's RET follows the failed checker return. -/
  ret : Returns permissions y (· = w)
  /-- The next instruction belongs to the calling parser. -/
  pc : w.pc = btcdRV64ParseBaseSigVerifierBase + 134
  /-- The enclosing parser's stack pointer is restored. -/
  stack : w.regs 2 = parserSP
  /-- The same goroutine runs throughout. -/
  thread : w.regs 27 = 0x6000
  /-- The value parser makes no further writes on error. -/
  memory : w.mem = y.mem
  /-- The parser reports no method and forwards the concrete pair. -/
  result : w.regs 10 = 0 ∧ w.regs 11 = btcdRV64ErrorITabBase ∧ w.regs 12 = window 5

/-- The byte parser returns the same encoding error through the
original verifier link without parsing a public key. -/
theorem DerReturned.parseWithFrame (result : DerReturned fault scratch u z c back y)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : SignatureParserFrame m flags i signature s t) :
    ∃ w, DerParsed t y w := by
  have fn := (entry.code (base := btcdRV64ParseBaseSigAndPubkeyBase)
    (bytes := btcdRV64ParseBaseSigAndPubkey) 5 rfl).after result.kept
  have saved : readLE y.mem encodingSP 8 = btcdRV64ParseBaseSigVerifierBase + 134 := by
    have keep : readLE z.mem (encodingSP + 0) 8 = readLE u.mem (encodingSP + 0) 8 := by
      rw [result.run.spills]
      exact policyFrame_spills.2
    rw [result.memory, result.reply.read _ _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide)),
      result.reply.box.frame _ _ (separate (by decide) (by decide) (by decide))]
    exact keep.trans (entry.call.saved.1.trans parser.path.links.1)
  have done := derParser (r := y.regs) fn.1 fn.2.1 result.stack
    ⟨by decide, readable (by decide)⟩ saved result.tag
  rw [← result.pc] at done
  obtain ⟨pre, w, trace, ret, step, addr, top, thread, mem, zero, tag, obj⟩ := done
  exact ⟨w, ⟨pre, w, trace, ret, step, rfl⟩, addr, top, thread.trans result.thread,
    mem, zero, tag, obj.trans result.object⟩

/-- A checked DER rejection returns the boxed error directly to the
enclosing parser through the saved verifier link. -/
theorem DerReturned.parse (result : DerReturned fault scratch u z c back y)
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t) :
    ∃ w, DerParsed t y w :=
  result.parseWithFrame entry.signatureFrame parser.signatureFrame

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
