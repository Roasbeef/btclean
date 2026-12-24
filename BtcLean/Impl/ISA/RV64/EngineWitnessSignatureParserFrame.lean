import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyParser

/-!
  # The shared RV64 signature parser frame

  After the parser has selected a call site, the return path only
  needs the signature slice and the saved caller state. The key is
  checked at the separate parser request.

  Checked claims:
  * The same parser frame follows from either key representation.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {sig : List UInt8} {op : UInt8} {signature key : Script.Token}
  {m : Memory} {s t : State} {flags : Script.Flags}

/-- Both parser prologues preserve the signature, engine, live caller
regions and executable code regardless of the public key length. -/
structure SignatureParserFrame (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature : Script.Token) (t out : State) : Prop where
  /-- Both actual calls, their links and the argument spills belong to this execution. -/
  path : ParserPath t out
  /-- The receiver register still contains the selected engine. -/
  engine : out.regs 16 = window 0
  /-- The signature argument still includes its hash-type byte. -/
  sigBytes : ParserSlice m out.mem (out.regs 13) (out.regs 14) signature.data
  /-- The thread guard remains at its initial value. -/
  guard : readLE out.mem (0x6000 + 16) 8 = 0x7000
  /-- The selected constructor fields retain their original values. -/
  fields : ConstructorView m out.mem flags i
  /-- All live caller memory outside the allocated frame remains intact. -/
  kept : Core.Heap.Preserved live old 296 m out.mem
  /-- Each linked method remains available in executable memory. -/
  code : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    verifierImages[j]? = some (.image base bytes) →
    Loaded live old out.mem base bytes (TextAccess permissions base bytes.size)

/-- A nonempty key parser call supplies the shared signature frame. -/
theorem ParserCall.signatureFrame (entry : ParserCall m flags i signature key s t) :
    SignatureParserFrame m flags i signature s t :=
  ⟨entry.path, entry.engine, entry.sigBytes, entry.guard, entry.fields, entry.kept, entry.code⟩

/-- An empty key parser call supplies the same signature frame. -/
theorem EmptyKeyParserCall.signatureFrame
    (entry : EmptyKeyParserCall m flags i sig signature op s t) :
    SignatureParserFrame m flags i signature s t :=
  ⟨entry.path, entry.engine, entry.sigBytes, entry.guard, entry.fields, entry.kept, entry.code⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
