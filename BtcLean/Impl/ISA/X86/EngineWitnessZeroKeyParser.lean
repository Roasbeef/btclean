import BtcLean.Impl.ISA.X86.EngineWitnessFlagParser
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyVerifier

/-!
  # The x86-64 byte parser with a nonempty signature and an empty key

  The parser receives the original slice descriptors. The signature
  has readable bytes in the selected input. The key has no bytes.

  Checked claims:
  * Both verifier prologues execute with the same thread, engine and flags.
  * The parser receives the exact signature, empty key and three call links.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig pk : List UInt8} {signature : Script.Token} {op : UInt8}
  {m : Memory} {a t : State} {flags : Script.Flags}

/-- Both verifier prologues call the byte parser with the empty key
slice and the original nonempty signature. -/
structure EmptyKeyParserCall (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig : List UInt8) (signature : Script.Token) (op : UInt8) (t out : State) : Prop where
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
  /-- The key has its original pointer and capacity, with an empty read span. -/
  keyWords : out.regs 0 = sliceBase 0xc000 signature.byteSize sig.length op ∧
    out.regs 3 = 0 ∧ out.regs 1 = sliceCapacity signature.byteSize sig.length op ∧
    UserSpan permissions.readable (out.regs 0) 0
  /-- A write outside the selected script cannot overwrite any signature byte. -/
  signatureGap : ∀ {addr : Word} {n : Nat}, DisjointRead addr n 0xc000 1050 →
    DisjointRead addr n (out.regs 7) signature.data.length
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

private theorem emptyKeyVerifierText
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m verifierImages := by
  apply ok.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The actual verifier runs both prologues and supplies the signature
bytes and the original empty key slice to the linked parser. -/
theorem VerifierCall.parseZeroKey
    (run : VerifierCall m flags i sig signature ⟨op, []⟩ a t)
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments))
    (seq : ZeroKeyPush sig signature op) (positive : 0 < signature.data.length) :
    ∃ out, EmptyKeyParserCall m flags i sig signature op t out := by
  have images := emptyKeyVerifierText ok
  obtain ⟨u, popped, base⟩ := run.path
  obtain ⟨out, route⟩ := popped.invokeParser base run.loaded
    ((verifierCode images 4 rfl).after run.kept)
  obtain ⟨ptr, len, cap, data, size, _⟩ := run.words
  obtain ⟨g, _, _, _, vm, k, n, c, x, y, _⟩ := route.2.1
  obtain ⟨si, addr, fit⟩ := popped.first.source positive
  have gap : ∀ {p : Word} {n : Nat}, DisjointRead p n 0xc000 1050 →
      DisjointRead p n (t.regs 7) signature.data.length := by
    intro p n free
    have frame : DisjointRead p n 0xc000 sig.length := by
      simpa using free.field 0 sig.length (by have := seq.length; omega)
    rw [data, addr]
    exact frame.field si _ fit
  have sigBytes : ParserSlice out.mem (out.regs 7) (out.regs 6) signature.data := by
    obtain ⟨_, _, _, _, bound, _⟩ := seq
    rw [x, y]
    refine ⟨size, data.symm ▸ popped.first.readable positive, ?_, positive, bound⟩
    intro j hj
    have away : DisjointRead parserFrame 808 (t.regs 7) signature.data.length :=
      gap (separate (by decide) (by decide) (by decide))
    exact (route.2.2.byte away hj).trans (run.contents.2 j hj)
  have empty : UserSpan permissions.readable (out.regs 0) 0 :=
    ⟨by simpa using (out.regs 0).isLt.le, by simp⟩
  obtain ⟨_, _, _, pc, top, bp, _⟩ := route.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, thread, _⟩ := popped.path
  obtain ⟨first, _, second, _, last, _⟩ := route.links base.link
  obtain ⟨keySaved, _, _, sigSaved, _, _, engineSaved⟩ := route.saved
  have kept := run.kept.trans route.kept
  refine ⟨out, route, ⟨pc, top, bp, g.trans (base.frame.2.2.1.trans thread)⟩,
    vm.trans base.engine, ⟨first, second, last⟩, ⟨keySaved, sigSaved, engineSaved⟩,
    ⟨k.trans ptr, n.trans len, c.trans cap, empty⟩, ?_, sigBytes,
    (route.2.2 _ _ (separate (by decide) (by decide) (by decide))).trans run.loaded.guard,
    ?_, kept, fun j idx => (verifierCode images j idx).after kept⟩
  · rw [x]
    exact fun free => gap free
  apply run.fields.after
  intro addr n read
  exact route.2.2 _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
