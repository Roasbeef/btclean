import RattleEncodingResult
import BtcLean.Impl.ISA.X86.EngineWitnessFlagLength

/-!
  # The caller's actual signature slice and machine state

  The parser has already performed its linked call. Its measured
  registers and memory discharge the entry conditions without new
  assumptions on alignment, arguments, code or the caller's link.

  Checked claims:
  * Every represented CHECKSIG parser call supplies the method's ABI.
  * Both successful returns resume at parseBaseSigAndPubkey +269.
  * An encoding error retains the stack link and the live frame.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}
variable {flags : BtcLean.Script.Flags} {sig : List UInt8}
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (EncodingReturned)

open BtcLean.Impl.ISA.Spend (PushSequence)
open BtcLean.Impl.ISA.RV64.EngineWitness (live old window separate outside)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {i : Nat} {signature key : BtcLean.Script.Token} {method : UInt8}
  {a u v : State}

/-- The parser's reached state supplies all memory permissions,
alignment, saved-link, consensus and measured-byte hypotheses. -/
theorem parser_encoding_input
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) :
    EncodingInput permissions u valueFrame flags signature.data := by
  have code := entry.code (base := btcdAMD64CheckSignatureEncodingBase)
    (bytes := btcdAMD64CheckSignatureEncoding) 2 rfl
  obtain ⟨_, start, top, _, _, _, _, _, _, data, _, _, _⟩ := entry.call
  have gap := (parser.separatedAt (atAddr := valueFrame) (count := 72) verifier seq
    (separate (by decide) (by decide) (by decide))).2
  obtain ⟨_, access, source, pos, bound⟩ := entry.sigBytes
  refine ⟨code.1, code.2.1, start, top, readable (by decide),
    writable (by decide) (by decide), by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    pos, entry.prefixBytes.1, ?_, ?_⟩
  · rw [entry.state.g]
    exact readable (by decide)
  · rw [entry.state.g]
    decide
  · rw [entry.state.g, entry.guard]
    decide
  · rw [entry.engine]
    exact readable (by decide)
  · rw [entry.engine]
    decide
  · rw [entry.engine]
    simpa using entry.fields.argument
  · rw [entry.engine]
    exact separate (by decide) (by decide) (by decide)
  · rw [data]
    exact ⟨access, source⟩
  · rw [data]
    exact gap
  · rw [List.length_dropLast]
    omega
  · rw [entry.link]
    decide

/-- Success executes a checked linked return to the parser with a nil
interface. Failure reaches exactly one of the DER constructor entries,
retaining the caller's live method argument and return link. -/
def ParserEncoding (u : State) (flags : BtcLean.Script.Flags) (sig : List UInt8)
    (method : UInt8) (k : Nat) (v : State) : Prop :=
  6 ≤ k ∧ CheckedTrace permissions u v ∧
    EncodingStop permissions u valueFrame flags sig v ∧
    (checkSignatureEncoding flags sig = .ok () →
      v.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧
      EncodingReturned permissions valueFrame u v) ∧
    readLE v.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧
    (readLE v.mem (valueFrame + 92) 4).truncate 32 = method.toBitVec.zeroExtend 32

/-- Starting at the parser's reached method call, both tested processors
agree with the Script encoding decision and the caller's saved words. -/
theorem parser_encoding
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) :
    Segment permissions { u with flags := .unknown }
      (ParserEncoding u flags signature.data method) := by
  have h := parser_encoding_input entry parser verifier seq
  refine h.finish.mono ?_
  rintro k v ⟨count, path, stop⟩
  have heap : v.mem = encodingWrites u.mem valueFrame u.regs := by
    rcases stop with ⟨_, _, _, _, _, _, _, _, _, _, _, mem⟩ | ⟨_, _, mem, _⟩
    · exact mem
    exact mem
  refine ⟨count, path, stop, ?_, ?_, ?_⟩
  · intro success
    rcases stop with ⟨_, ret⟩ | ⟨bad, _⟩
    · exact ⟨ret.2.1.trans entry.link, ret⟩
    rw [success] at bad
    contradiction
  · rw [heap, encoding_link, entry.link]
  simp (disch := decide) only [heap, encodingWrites, DisjointRead.read_field]
  exact entry.state.saved.1

#assert_axioms parser_encoding_input
#assert_axioms parser_encoding

end BtcLean.Impl.ISA.X86.Rattle
