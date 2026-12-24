import BtcLean.Impl.ISA.X86.EngineWitnessDerParser
import BtcLean.Impl.ISA.X86.ExecuteVerifierSelect
import BtcLean.Impl.ISA.X86.ExecuteVerifierReturn

/-!
  # The x86-64 rejected verifier record under DERSIG

  The outer parser's branch depends on the actual returned interface.
  It clears the verifier record without entering script selection.

  Checked claims:
  * The original constructor receives the script-error pair unchanged.
  * The 112-byte record clear preserves the boxed error and the links.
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
open Scan (Framed)

variable {fault : DerFailure} {c back y w b : State} {scratch : Memory}

/-- The enclosing parser returns a cleared verifier record and the
concrete script error at the constructor's actual continuation. -/
structure DerRecord (t w b : State) : Prop where
  /-- The return follows the previous byte parser's checked RET. -/
  ret : Returns permissions w (· = b)
  /-- The constructor resumes at its saved link. -/
  pc : b.pc = btcdAMD64NewBaseSigVerifierBase + 143
  /-- The stack again belongs to the constructor. -/
  stack : b.regs 4 = parserFrame + 80
  /-- The constructor regains its caller frame. -/
  base : b.regs 5 = parserFrame + 472
  /-- The thread-local base and XMM15 registers survive. -/
  abi : b.fsBase = t.fsBase ∧ b.regs 46 = 0 ∧ b.regs 47 = 0
  /-- The same goroutine remains active. -/
  thread : b.regs 14 = 0x6000
  /-- The enclosing parser clears all fourteen local record words. -/
  memory : b.mem = recordResult w.mem parserFrame w.regs false
  /-- The interface still denotes the boxed script error. -/
  pair : b.regs 0 = btcdAMD64ErrorITabBase ∧ b.regs 3 = window 5

/-- The outer parser writes only its fourteen local record words. -/
theorem DerRecord.frame (record : DerRecord t w b) :
    Framed w.mem b.mem (parserFrame + 80) 112 := by
  rw [record.memory]
  exact recordFramed _ _ _ _

/-- The earlier caller's live memory is unchanged by the record clear. -/
theorem DerRecord.kept (record : DerRecord t w b) :
    Core.Heap.Preserved live old 296 w.mem b.mem :=
  fun _ _ held gap => record.frame _ _ (outside (by decide) (by decide) held gap)

/-- The linked verifier returns the DER error using just the live frames,
original call and reached parser result. -/
theorem DerParsed.recordWithFrame {sig : List UInt8} (parsed : DerParsed t y w)
    (result : DerReturned fault scratch u z c back y)
    (entry : EncodingReturnFrame m t u method)
    (parser : ParserReturnFrame m flags i signature s t)
    (verifier : VerifierCall m flags i sig signature key a s) :
    ∃ b, DerRecord t w b := by
  have code := (entry.code (base := btcdAMD64ParseBaseSigVerifierBase)
    (bytes := btcdAMD64ParseBaseSigVerifier) 4 rfl).after result.kept
  rw [← parsed.memory] at code
  have frame := result.callerWithFrame entry
  rw [← parsed.memory] at frame
  obtain ⟨_, _, base⟩ := verifier.path
  obtain ⟨_, bp, ret, _⟩ := parser.path.links base.link
  have saved := (frame (parserFrame + 72) 8
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans ret
  have caller := (frame (parserFrame + 64) 8
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans bp
  obtain ⟨_, x, branch, regs, mem, seg, next⟩ :=
    selectRecord (r := w.regs) (f := w.flags) (fs := w.fsBase) code.1 code.2.1
  rw [← parsed.pc] at branch
  have path : CheckedTrace permissions w x := branch
  rw [parsed.result.2.1, ite_eq_right (by decide)] at next
  rw [← mem] at code saved
  obtain ⟨b, reply, addr, top, bp, g, fs, lo, hi, same, tag, obj⟩ :=
    parseBaseResult (p := permissions) (sp := parserFrame) (s := x) false
      code.1 code.2.1 next (by rw [regs]; exact parsed.stack)
      (writable (by decide) (by decide)) (readable (by decide))
      (by rw [regs]; exact parsed.abi.2.1) (by rw [regs]; exact parsed.abi.2.2) saved
  rw [regs] at g tag obj same
  rw [mem] at same bp
  exact ⟨b, Returns.prepend path reply, addr, top, bp.trans caller,
    ⟨fs.trans (seg.trans parsed.abi.1), lo, hi⟩, g.trans parsed.thread, same,
    tag.trans parsed.result.2.1, obj.trans parsed.result.2.2⟩

/-- The checked non-nil branch returns the script-error pair to the
original constructor through its saved return address. -/
theorem DerParsed.record {sig : List UInt8} (parsed : DerParsed t y w)
    (result : DerReturned fault scratch u z c back y)
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s) :
    ∃ b, DerRecord t w b := by
  exact parsed.recordWithFrame result entry.returnFrame parser.returnFrame verifier

/-- The constructor still sees the original converted error object. -/
theorem DerRecord.fields (record : DerRecord t w b) (parsed : DerParsed t y w)
    (result : DerReturned fault scratch u z c back y) :
    ErrorAt b.mem (window 5) (word fault.code) fault.message.2.1 fault.message.2.2 := by
  have data := result.fields
  rw [← parsed.memory] at data
  exact data.after record.frame (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
