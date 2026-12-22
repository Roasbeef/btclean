import BtcLean.Impl.ISA.X86.EngineWitnessFlagVerifier
import BtcLean.Impl.ISA.X86.EngineWitnessParserEntry

/-!
  # Both flagged x86-64 verifier prologues reach the byte parser

  Follow the actual linked calls into parseBaseSigVerifier and
  parseBaseSigAndPubkey. Read the pointers from the measured spill
  slots and the return addresses from their nested call frames.

  Checked claims:
  * The parser receives both bounded payloads and the original engine flags.
  * Both nested links, the CHECKSIG link and the argument spills survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig pk : List UInt8} {signature key : Script.Token}
  {m : Memory} {a t : State} {flags : Script.Flags}

/-- The checked parser calls recover the actual key and signature
slices, return addresses, original engine fields and code. -/
structure ParserCall (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (t out : State) : Prop where
  /-- Both prologues run in the original caller's memory. -/
  path : ParserPath t out
  /-- The parser PC, frame, stack and goroutine are the measured ABI values. -/
  entry : out.pc = btcdAMD64ParseBaseSigAndPubkeyBase ∧ out.regs 4 = parserFrame ∧
    out.regs 5 = parserFrame + 64 ∧ out.regs 14 = 0x6000
  /-- The receiver still names the original engine. -/
  engine : out.regs 9 = window 0
  /-- The three saved links return to the actual parser, constructor and CHECKSIG sites. -/
  links : readLE out.mem parserFrame 8 = btcdAMD64ParseBaseSigVerifierBase + 118 ∧
    readLE out.mem (parserFrame + 72) 8 = btcdAMD64NewBaseSigVerifierBase + 143 ∧
    readLE out.mem (parserFrame + 480) 8 = btcdAMD64OpcodeCheckSigBase + 2010
  /-- The two pointer spills and the receiver spill match the argument registers. -/
  saved : readLE out.mem (parserFrame + 192) 8 = out.regs 0 ∧
    readLE out.mem (parserFrame + 216) 8 = out.regs 7 ∧
    readLE out.mem (parserFrame + 240) 8 = out.regs 9
  /-- The public key is the entire second unlocking payload. -/
  keyBytes : ParserSlice out.mem (out.regs 0) (out.regs 3) key.data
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

private theorem verifierText
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m verifierImages := by
  apply ok.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- Both linked verifier prologues pass the same slices and the original
engine to the byte parser, retaining the measured links and spills. -/
theorem VerifierCall.parse (run : VerifierCall m flags i sig signature key a t)
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments))
    (seq : PushSequence sig [signature, key]) :
    ∃ out, ParserCall m flags i signature key t out := by
  have images := verifierText ok
  obtain ⟨u, popped, base⟩ := run.path
  obtain ⟨out, route⟩ := popped.invokeParser base run.loaded
    ((verifierCode images 4 rfl).after run.kept)
  obtain ⟨ptr, len, _, data, size, _⟩ := run.words
  obtain ⟨keyBytes, sigBytes⟩ := route.inputsFrom popped ptr len data size
    run.contents.1 run.contents.2 seq
  obtain ⟨_, _, _, pc, top, bp, _⟩ := route.1
  obtain ⟨g, _, _, _, vm, _⟩ := route.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, thread, _⟩ := popped.path
  obtain ⟨first, _, second, _, last, _⟩ := route.links base.link
  obtain ⟨keySaved, _, _, sigSaved, _, _, engineSaved⟩ := route.saved
  have kept := run.kept.trans route.kept
  refine ⟨out, route, ⟨pc, top, bp, g.trans (base.frame.2.2.1.trans thread)⟩,
    vm.trans base.engine, ⟨first, second, last⟩, ⟨keySaved, sigSaved, engineSaved⟩,
    keyBytes, sigBytes, (route.2.2 _ _ (separate (by decide) (by decide) (by decide))).trans
      run.loaded.guard, ?_, kept, fun j idx => (verifierCode images j idx).after kept⟩
  apply run.fields.after
  intro addr n read
  exact route.2.2 _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
