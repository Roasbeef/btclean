import BtcLean.Impl.ISA.X86.EngineWitnessDerRecord
import BtcLean.Impl.ISA.X86.EngineWitnessConstructedFrame

/-!
  # The x86-64 return of the DER error to CHECKSIG

  The constructor handles the same tagged return used by its ordinary
  parser path. The only extra writable memory is the conversion box.

  Checked claims:
  * The error and constructor return use the original saved links.
  * Both the boxed object and the higher opcode caller survive.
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

variable {fault : DerFailure} {c back y w b d : State} {scratch : Memory}

/-- The checked constructor return preserves the higher caller and
forwards precisely the boxed error created by the signature method. -/
structure DerConstructed (m : Memory) (fault : DerFailure) (t b d : State) : Prop where
  /-- These are the existing checked constructor writes and RET. -/
  built : KeyHash.Constructed b d
  /-- The opcode regains its goroutine. -/
  thread : d.regs 14 = 0x6000
  /-- The conversion path also restores the thread-local base. -/
  tls : d.fsBase = t.fsBase
  /-- The exact script-error pair is available in the opcode registers. -/
  pair : d.regs 0 = btcdAMD64ErrorITabBase ∧ d.regs 3 = window 5
  /-- The destination holds the selected code and string header. -/
  fields : ErrorAt d.mem (window 5) (word fault.code) fault.message.2.1 fault.message.2.2
  /-- The original loaded code and data remain available. -/
  kept : Core.Heap.Preserved live old 296 m d.mem
  /-- The parser path and constructor write below the opcode's inputs. -/
  frame : DerFrame t.mem d.mem (constructorSP + 696)

/-- The constructor receives the same DER record and saved links through
the two verified return frames. -/
theorem DerRecord.constructWithFrame {sig : List UInt8} (record : DerRecord t w b)
    (parsed : DerParsed t y w) (result : DerReturned fault scratch u z c back y)
    (entry : EncodingReturnFrame m t u method)
    (parser : ParserReturnFrame m flags i signature s t)
    (verifier : VerifierCall m flags i sig signature key a s) :
    ∃ d, DerConstructed m fault t b d := by
  have caller := result.callerWithFrame entry
  have first := result.kept
  rw [← parsed.memory] at caller first
  have changed := (entry.kept.trans first).trans record.kept
  have link : readLE b.mem (constructorSP + 400) 8 = btcdAMD64OpcodeCheckSigBase + 2010 := by
    rw [record.frame _ _ (separate (by decide) (by decide) (by decide)),
      caller _ _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
    exact parser.links.2.2
  have frame : DerFrame t.mem b.mem (constructorSP + 696) :=
    (caller.extend (by decide)).trans (DerFrame.stack record.frame (by decide) (by decide))
  have data := record.fields parsed result
  have initial := verifier.loaded.base.after parser.path.kept
  have after : Core.Heap.Preserved live old 296 t.mem u.mem :=
    fun _ _ held gap => entry.call.frame _ _ (outside (by decide) (by decide) held gap)
  have code := initial.after ((after.trans first).trans record.kept)
  obtain ⟨d, ret, pc, mem, top, bp, thread, fs, lo, hi, tag, obj⟩ :=
    constructorReturn (s := b) (sp := constructorSP) (p := permissions) code.1 code.2.1
      record.pc record.stack (readable (by decide)) (writable (by decide) (by decide))
      record.abi.2.1 record.abi.2.2 link (fun h =>
        ((by decide : btcdAMD64ErrorITabBase ≠ 0) (record.pair.1.symm.trans h)).elim)
  have built : KeyHash.Constructed b d :=
    ⟨ret, pc, mem, ⟨top, bp⟩, ⟨thread.trans record.thread, fs, lo, hi⟩, tag, obj⟩
  have kept : Core.Heap.Preserved live old 296 b.mem d.mem :=
    fun _ _ held gap => built.frame _ _ (outside (by decide) (by decide) held gap)
  exact ⟨d, built, thread.trans record.thread, fs.trans record.abi.1,
    ⟨tag.trans record.pair.1, obj.trans record.pair.2⟩,
    data.after built.frame (separate (by decide) (by decide) (by decide)), changed.trans kept,
    frame.trans (DerFrame.stack built.frame (by decide) (by decide))⟩

/-- The constructor returns the original pair through the opcode link
and preserves the error at its actual heap address. -/
theorem DerRecord.construct {sig : List UInt8} (record : DerRecord t w b)
    (parsed : DerParsed t y w) (result : DerReturned fault scratch u z c back y)
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s) :
    ∃ d, DerConstructed m fault t b d := by
  exact record.constructWithFrame parsed result entry.returnFrame parser.returnFrame verifier

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
