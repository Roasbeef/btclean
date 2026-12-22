import BtcLean.Impl.ISA.X86.EngineWitnessFlagRemoval
import BtcLean.Impl.ISA.X86.EngineWitnessRemovalResult

/-!
  # The x86-64 script returned by removeSignature

  The selected verifier supplies the locking program and the entire
  signature. The linked code builds its canonical push encoding and
  scans the 25-byte script. The two allocators have independent
  scratch. The checked returns deliver the signing script.

  Checked claims:
  * For all scratch choices the returned bytes equal keyHashCode.
  * The caller, engine flags and transaction header survive both returns.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script (findAndDelete)

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token}
  {m : Memory} {s a t p : State} {flags : Script.Flags}
  {r j : State} {sig hash : List UInt8}

/-- The checked pattern builder, scanner and return on both input
and output allocation responses lead to the given continuation. -/
def RemovalScan (hash : List UInt8) (signature : Script.Token) (j : State)
    (post : State → Prop) : Prop :=
  ∃ l k, PatternEntry j l ∧ PatternAllocation signature l k ∧
    PatternSaved signature j k ∧ PatternCode k.mem ∧
    ∀ scratch, ∃ g o dest z1 z2 z3 a, BufferGrant patternAllocSP patternPtr
      (X86.Execute.patternLink signature.data.length) scratch k g ∧
      PatternHeader signature g o ∧ PatternMove signature j o dest ∧
      PatternCopy signature.data dest z1 ∧ PatternOutput j signature.data z1 z2 ∧
      PatternFind j hash signature.data z2 z3 ∧
      findAndDelete (ShaReply.argument z3.mem (z3.regs 0) (z3.regs 3))
        (ShaReply.argument z3.mem (z3.regs 7) (z3.regs 6)) = keyHashCode hash signature.data ∧
      FindRequest z3 a ∧ ∀ privateStack, ∃ b s,
        BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) privateStack a b ∧
        X86.CheckedTrace permissions b s ∧ s.mem = b.mem ∧
        FindAt hash signature.data 0 0 [] false s ∧
        ∃ t, RemovalResult hash signature.data j s t ∧ post t

/-- Both linked returns preserve the represented engine selected by
the caller, including its eight copied transaction words. -/
theorem RemovalReached.restored
    (reached : RemovalReached m flags i hash signature p r j)
    (result : RemovalResult hash signature.data j s t) :
    ConstructorView m t.mem flags i := by
  have view := reached.fields
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (result.upper _ _ (by decide) (by decide)).trans
      view.argument
  · exact (result.upper _ _ (by decide) (by decide)).trans
      view.index
  · intro k hk
    apply Eq.trans _ (view.header k hk)
    apply result.upper
    · interval_cases k <;> decide
    interval_cases k <;> decide
  · exact (result.upper _ _ (by decide) (by decide)).trans
      view.witness
  · exact (result.upper _ _ (by decide) (by decide)).trans
      view.taproot

/-- Building the measured pattern and running findAndDelete yields the
independent P2PKH signing script for every pair of allocator responses. -/
theorem RemovalReached.scan (reached : RemovalReached m flags i hash signature p r j)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (seq : PushSequence sig [signature, key])
    (digest : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    RemovalScan hash signature j fun result =>
      ShaReply.argument result.mem (result.regs 0) (result.regs 3) =
        keyHashCode hash signature.data ∧
      ConstructorView m result.mem flags i ∧
      Core.Heap.Preserved live old 296 m result.mem := by
  have equal := (equalCodeIn digest).after reached.kept
  obtain ⟨_, _, invoke⟩ := reached.path
  have reads := reached.inputs
  obtain ⟨l, start⟩ := invoke.pattern
  obtain ⟨k, request⟩ := start.allocate invoke reads
  have gap := (parser.separatedAt (atAddr := patternAllocSP) (count := 200) verifier seq
    (separate (by decide) (by decide) (by decide))).2
  have saved := request.savedWith start invoke reads gap
  have images := request.code start invoke digest reached.kept
  obtain ⟨_, _, _, _, _, _, _, _, sb, _⟩ := parser.path.2.1
  obtain ⟨_, popped, _⟩ := verifier.path
  obtain ⟨_, _, _, ptr, _⟩ := verifier.words
  obtain ⟨offset, loc, fit⟩ := popped.first.source parser.sigBytes.2.2.2.1
  have origin := reads.originWith (off := offset) (by rw [sb, ptr, loc])
    (fit.trans seq.pairLength)
  refine ⟨l, k, start, request, saved, images, ?_⟩
  intro scratch
  obtain ⟨g, grant⟩ := request.grant saved images scratch
  obtain ⟨o, header⟩ := request.header saved images grant
  obtain ⟨dest, move⟩ := header.invoke request saved grant
  have source := move.source request saved grant header origin
  have limit := reads.full.2.2.2.2
  obtain ⟨z1, payload⟩ := move.copy source limit
  obtain ⟨z2, result⟩ := payload.finish start request saved grant header move
  obtain ⟨z3, find⟩ := result.find invoke reads payload size
  obtain ⟨a, ask⟩ := find.reserve limit
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result, find,
    find.inputs size limit, ask, ?_⟩
  intro privateStack
  obtain ⟨b, answer⟩ := ask.grant find privateStack
  have view := ask.view answer find result equal size limit
  obtain ⟨s, run, mem, active⟩ := ask.start answer view
  obtain ⟨t, done⟩ := active.finish invoke reads start request grant header
    move payload result find ask answer mem
  exact ⟨b, s, answer, run, mem, active, t, done, done.code.trans reached.code,
    reached.restored done, reached.kept.trans done.kept⟩

/-- These are the checked search call, allocator reply and scanner
entry immediately before the selected removal result. -/
def RemovalScan.Frame (hash : List UInt8) (signature : Script.Token) (j s : State) : Prop :=
  ∃ z₁ z₂ a b stack, PatternFind j hash signature.data z₁ z₂ ∧ FindRequest z₂ a ∧
    BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) stack a b ∧
    X86.CheckedTrace permissions b s

/-- Further processing of each measured return preserves the two
original allocations and the scanner path chosen for those replies. -/
theorem RemovalScan.continueWithFrame {before after : State → Prop}
    (path : RemovalScan hash signature j before)
    (more : ∀ {s t}, RemovalResult hash signature.data j s t →
      RemovalScan.Frame hash signature j s → before t → after t) :
    RemovalScan hash signature j after := by
  obtain ⟨l, k, start, request, saved, images, go⟩ := path
  refine ⟨l, k, start, request, saved, images, fun scratch => ?_⟩
  obtain ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, later⟩ := go scratch
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, view, t, done, rest⟩ := later privateStack
  exact ⟨b, s, answer, run, mem, view, t, done,
    more done ⟨z2, z3, a, b, privateStack, find, ask, answer, run⟩ rest⟩

/-- Each scanner response can also be extended using just its removal result. -/
theorem RemovalScan.continueWith {before after : State → Prop}
    (path : RemovalScan hash signature j before)
    (more : ∀ {s t}, RemovalResult hash signature.data j s t → before t → after t) :
    RemovalScan hash signature j after :=
  path.continueWithFrame fun done _ => more done

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
