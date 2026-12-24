import BtcLean.Impl.ISA.X86.EngineWitnessFlagParser

/-!
  # Shared x86-64 parser return frame

  Once the primitive result is known, the caller uses only the linked
  path, saved links, receiver, signature, guard and preserved regions.
  None of those facts depends on a positive public-key length.

  Checked claims:
  * The ordinary parser call supplies the complete shared return frame.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

/-- The live parser state needed by both the parsing and DER returns. -/
structure ParserReturnFrame (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature : Script.Token) (t out : State) : Prop where
  /-- Both prologues run in the original caller's memory. -/
  path : ParserPath t out
  /-- The receiver still names the original engine. -/
  engine : out.regs 9 = window 0
  /-- The three saved links return to the actual parser, constructor and CHECKSIG sites. -/
  links : readLE out.mem parserFrame 8 = btcdAMD64ParseBaseSigVerifierBase + 118 ∧
    readLE out.mem (parserFrame + 72) 8 = btcdAMD64NewBaseSigVerifierBase + 143 ∧
    readLE out.mem (parserFrame + 480) 8 = btcdAMD64OpcodeCheckSigBase + 2010
  /-- The signature still includes its final hash-type byte. -/
  sigBytes : ParserSlice out.mem (out.regs 7) (out.regs 6) signature.data
  /-- The original thread guard remains available at this entry. -/
  guard : readLE out.mem (0x6000 + 16) 8 = 0x7000
  /-- All constructor fields retain their original values. -/
  fields : ConstructorView m out.mem flags i
  /-- Every protected region outside the caller frame remains unchanged. -/
  kept : Core.Heap.Preserved live old 296 m out.mem
  /-- Every linked method remains mapped and executable. -/
  code : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    verifierImages[j]? = some (.image base bytes) →
    Loaded live old out.mem base bytes (UserSpan permissions.executable base bytes.size)

/-- An ordinary parser call supplies the path, links, fields and frame
used by the verifier return independently of the key bytes. -/
theorem ParserCall.returnFrame {m : Memory} {flags : Script.Flags} {i : Nat}
    {signature key : Script.Token} {t out : State}
    (call : ParserCall m flags i signature key t out) :
    ParserReturnFrame m flags i signature t out :=
  ⟨call.path, call.engine, call.links, call.sigBytes, call.guard, call.fields,
    call.kept, call.code⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
