import BtcLean.Impl.ISA.X86.EngineWitnessParserReturnFrame
import BtcLean.Impl.ISA.X86.EngineWitnessDerReturn
import BtcLean.Impl.ISA.X86.ExecuteDerParser
import BtcLean.Impl.ISA.Spend.DerFrame

/-!
  # The x86-64 failed DER parser continuation

  The checked error is returned before any public-key or signature
  parser service is entered. In particular the script-error interface
  stays separate from the parser's generic failure interface.

  Checked claims:
  * The parser resumes through the link it received from its caller.
  * It returns the original boxed error and keeps all higher frames.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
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
    DerFrame u.mem y.mem (valueFrame + 72) := by
  have first : Framed u.mem z.mem valueFrame 72 := by
    rw [result.run.spills, encodingWrites]
    iterate 2 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  have left := DerFrame.stack (limit := valueFrame + 72) first (by decide) (by decide)
  have right := DerFrame.stack (limit := valueFrame + 72) result.reply.box.frame
    (by decide) (by decide)
  rw [result.memory]
  refine (left.trans right).trans ?_
  intro x n gap boxed
  exact result.reply.read x n (fun j hj => Nat.le_trans (by decide) (gap j hj))
    (DerFrame.slotGap gap (by decide) (by decide))
    (DerFrame.slotGap gap (by decide) (by decide)) boxed

/-- The encoding call and error path preserve the parser's caller frame. -/
theorem DerReturned.callerWithFrame (result : DerReturned fault scratch u z c back y)
    (entry : EncodingReturnFrame m t u method) :
    DerFrame t.mem y.mem (parserFrame + 64) :=
  (DerFrame.stack entry.call.frame (by decide) (by decide)).trans
    (result.frame.extend (by decide))

/-- Both checked segments and the conversion preserve the parser
caller's memory above its argument area. -/
theorem DerReturned.caller (result : DerReturned fault scratch u z c back y)
    (entry : EncodingRequest m flags i signature key t u method) :
    DerFrame t.mem y.mem (parserFrame + 64) := by
  exact result.callerWithFrame entry.returnFrame

/-- The value parser forwards the same non-nil error and nil method
through its actual return to parseBaseSigVerifier. -/
structure DerParsed (t y w : State) : Prop where
  /-- The parser's RET follows the failed checker return. -/
  ret : Returns permissions y (· = w)
  /-- The next instruction belongs to the calling parser. -/
  pc : w.pc = btcdAMD64ParseBaseSigVerifierBase + 118
  /-- The enclosing parser's stack pointer is restored. -/
  stack : w.regs 4 = parserFrame + 8
  /-- The enclosing parser regains its base pointer. -/
  base : w.regs 5 = t.regs 5
  /-- The thread-local base and zero vector survive. -/
  abi : w.fsBase = t.fsBase ∧ w.regs 46 = 0 ∧ w.regs 47 = 0
  /-- The same goroutine runs throughout. -/
  thread : w.regs 14 = 0x6000
  /-- The value parser makes no further writes on error. -/
  memory : w.mem = y.mem
  /-- The parser reports no method and forwards the concrete pair. -/
  result : w.regs 0 = 0 ∧ w.regs 3 = btcdAMD64ErrorITabBase ∧ w.regs 1 = window 5

/-- The returned DER error travels through the same parser frame and
restores the verifier's caller state. -/
theorem DerReturned.parseWithFrame {sig : List UInt8}
    (result : DerReturned fault scratch u z c back y)
    (entry : EncodingReturnFrame m t u method)
    (parser : ParserReturnFrame m flags i signature s t)
    (verifier : VerifierCall m flags i sig signature key a s) :
    ∃ w, DerParsed t y w := by
  have fn := (entry.code (base := btcdAMD64ParseBaseSigAndPubkeyBase)
    (bytes := btcdAMD64ParseBaseSigAndPubkey) 3 rfl).after result.kept
  have bp := (result.frame (valueFrame + 128) 8
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans entry.state.saved.2.2.1
  have saved := (result.frame (valueFrame + 136) 8
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans entry.state.saved.2.2.2.1
  have done := derParser (r := y.regs) (f := y.flags) (fs := y.fsBase) fn.1 fn.2.1
    (readable (by decide)) result.stack saved result.tag
  rw [← result.pc] at done
  obtain ⟨pre, w, trace, ret, step, addr, top, base, g, fs, lo, hi, mem, zero, tag, obj⟩ := done
  obtain ⟨_, _, call⟩ := verifier.path
  obtain ⟨_, _, l, h, _⟩ := parser.path.2.1
  obtain ⟨tls, low, high⟩ := entry.state.abi
  exact ⟨w, ⟨pre, w, trace, ret, step, rfl⟩, addr, top, base.trans bp,
    ⟨fs.trans (result.tls.trans tls),
      lo.trans (result.lo.trans (low.trans (l.trans call.frame.2.2.2.2.1))),
      hi.trans (result.hi.trans (high.trans (h.trans call.frame.2.2.2.2.2)))⟩,
    g.trans result.thread, mem, zero, tag, obj.trans result.object⟩

/-- A checked DER rejection returns the boxed error directly to the
enclosing parser through the saved verifier link. -/
theorem DerReturned.parse {sig : List UInt8} (result : DerReturned fault scratch u z c back y)
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s) :
    ∃ w, DerParsed t y w := by
  exact result.parseWithFrame entry.returnFrame parser.returnFrame verifier

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
