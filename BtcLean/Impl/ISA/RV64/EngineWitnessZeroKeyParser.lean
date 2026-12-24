import BtcLean.Impl.ISA.RV64.EngineWitnessFlagParser

/-!
  # An empty key and a nonempty signature at the RV64 parser

  The key may have a nil pointer or a pointer into the selected script.
  No byte access to the empty range is needed.

  Checked claims:
  * Both parser prologues pass the original empty key slice, the full
    signature and the selected constructor's fields to the byte parser.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m left right : Memory} {s z a t : State} {flags : Script.Flags}

/-- The parser receives the precise empty key header, the nonempty
signature and the original constructor and caller fields. -/
structure EmptyKeyParserCall (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig : List UInt8) (signature : Script.Token) (op : UInt8) (t out : State) : Prop where
  /-- Both actual calls, their links and the argument spills belong to this execution. -/
  path : ParserPath t out
  /-- The receiver register still contains the selected engine. -/
  engine : out.regs 16 = window 0
  /-- The key retains the tokenizer's pointer, zero length and exact capacity. -/
  keyWords : out.regs 10 = sliceBase 0xc000 signature.byteSize sig.length op ∧
    out.regs 11 = 0 ∧ out.regs 12 = sliceCapacity signature.byteSize sig.length op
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
theorem VerifierCall.parseZeroKey
    (run : VerifierCall m flags i sig signature ⟨op, []⟩ a t)
    (check : ReachedCheckSig m flags i sig hash signature ⟨op, []⟩ s z left right a)
    (ok : Segment.Installed m (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash)
      verifierSegments))
    (sizeSig : 0 < signature.data.length ∧ signature.data.length ≤ 520) :
    ∃ out, EmptyKeyParserCall m flags i sig signature op t out := by
  have images := verifierText ok
  obtain ⟨out, route⟩ := run.path.invokeParser run.loaded
    ((verifierCode images 6 rfl).after run.kept) run.guard
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  have kept := run.kept.trans route.kept
  obtain ⟨_, _, _, _, _, first, _⟩ := call
  obtain ⟨_, _, data, len, cap, ptr, n, _⟩ := route.args
  have keyBytes : out.regs 10 = sliceBase 0xc000 signature.byteSize sig.length op ∧
      out.regs 11 = 0 ∧ out.regs 12 = sliceCapacity signature.byteSize sig.length op :=
    ⟨data.trans run.path.publicKey.1, len.trans run.path.publicKey.2.1,
      cap.trans run.path.publicKey.2.2⟩
  have sigBytes : ParserSlice m out.mem (out.regs 13) (out.regs 14) signature.data := by
    have sb := first.2.2 sizeSig.1
    rw [ptr, n, run.path.signatureWords.1]
    exact ⟨run.path.signatureWords.2.1, sb, sb.after kept, sizeSig⟩
  refine ⟨out, route, route.args.2.1.trans run.path.engine, keyBytes, sigBytes,
    (route.frame _ _ (separate (by decide) (by decide) (by decide))).trans run.guard, ?_,
    kept, fun j idx => (verifierCode images j idx).after kept⟩
  apply run.fields.after
  intro addr n read
  exact route.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
