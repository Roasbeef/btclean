import BtcLean.Impl.ISA.RV64.EngineWitnessFlagVerifier
import BtcLean.Impl.ISA.RV64.EngineWitnessParserInputs

/-!
  # Both flagged RV64 verifier prologues reach the byte parser

  Follow the direct call from newBaseSigVerifier into the verifier
  parser and the nested call into parseBaseSigAndPubkey. The second
  call still has the two original slices, including the hash-type byte.

  Checked claims:
  * The checked calls preserve the caller links and spill all seven arguments.
  * The parser receives both bounded payloads and the original engine flags.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m left right : Memory} {s z a t : State} {flags : Script.Flags}

/-- The linked byte parser receives the same nonempty key and signature
slices, original engine fields and all necessary linked methods. -/
structure ParserCall (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (t out : State) : Prop where
  /-- Both actual calls, their links and the argument spills belong to this execution. -/
  path : ParserPath t out
  /-- The receiver register still contains the selected engine. -/
  engine : out.regs 16 = window 0
  /-- The public key argument is the complete second unlocking payload. -/
  keyBytes : ParserSlice m out.mem (out.regs 10) (out.regs 11) key.data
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

/-- The two actual parser prologues preserve the argument slices and
the caller's initialized engine for every consensus flag word. -/
theorem VerifierCall.parse (run : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (ok : Segment.Installed m (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash)
      verifierSegments))
    (seq : PushSequence sig [signature, key]) :
    ∃ out, ParserCall m flags i signature key t out := by
  have images := verifierText ok
  obtain ⟨out, route⟩ := run.path.invokeParser run.loaded
    ((verifierCode images 6 rfl).after run.kept) run.guard
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨keyBytes, sigBytes⟩ := route.inputsFrom run.path call seq
  have kept := run.kept.trans route.kept
  refine ⟨out, route, route.args.2.1.trans run.path.engine, keyBytes, sigBytes,
    (route.frame _ _ (separate (by decide) (by decide) (by decide))).trans run.guard, ?_,
    kept, fun j idx => (verifierCode images j idx).after kept⟩
  apply run.fields.after
  intro addr n read
  exact route.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
