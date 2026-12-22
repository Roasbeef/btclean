import BtcLean.Impl.ISA.RV64.EngineWitnessFlagRemoval
import BtcLean.Impl.ISA.RV64.EngineWitnessRemovalResult

/-!
  # The RV64 script returned by removeSignature

  The selected verifier supplies the locking program and the entire
  signature. The linked code builds its canonical push encoding and
  scans the 25-byte script. The two allocators have independent
  scratch. The checked returns deliver the signing script.

  Checked claims:
  * For all scratch choices the returned bytes equal keyHashCode.
  * The caller, engine flags and transaction header survive both returns.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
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
  ∃ k l, PatternCall j k ∧ PatternRequest signature.data k l ∧
  ∀ scratch, ∃ u v w y z f g,
    PatternAllocation scratch signature.data l u ∧ PatternFilled j signature.data u v ∧
    PatternMove j signature.data v w ∧ PatternCopy signature.data w y ∧
    PatternOutput j signature.data y z ∧ PatternFind hash signature.data z f ∧
    findAndDelete (ShaReply.argument f.mem (f.regs 10) (f.regs 11))
      (ShaReply.argument f.mem (f.regs 13) (f.regs 14)) = keyHashCode hash signature.data ∧
    FindRequest f g ∧
    ∀ privateStack, ∃ b s, FindAllocation privateStack g b ∧
      RV64.CheckedTrace permissions b s ∧ s.mem = b.mem ∧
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
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans
      view.argument
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans
      view.index
  · intro k hk
    apply Eq.trans _ (view.header k hk)
    apply result.upper
    · interval_cases k <;> decide
    · interval_cases k <;> decide
    interval_cases k <;> exact separate (by decide) (by decide) (by decide)
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans
      view.witness
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans
      view.taproot

/-- Building the measured pattern and running findAndDelete yields the
independent P2PKH signing script for every pair of allocator responses. -/
theorem RemovalReached.scan (reached : RemovalReached m flags i hash signature p r j)
    (digest : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    RemovalScan hash signature j fun result =>
      ShaReply.argument result.mem (result.regs 10) (result.regs 11) =
        keyHashCode hash signature.data ∧
      ConstructorView m result.mem flags i ∧
      Core.Heap.Preserved live old 296 m result.mem := by
  have equal := (equalCodeIn digest).after reached.kept
  obtain ⟨_, _, call⟩ := reached.path
  have support := (DigestLayout.setupIn digest).2.after reached.kept
  have byte := DigestLayout.reloadIn (a := btcdRV64ByteTypeBase) (code := btcdRV64ByteType)
    digest 46 rfl (descriptor 38 rfl (by decide +kernel))
  obtain ⟨k, start⟩ := call.pattern
  obtain ⟨l, ask⟩ := start.request call support (byte.after reached.kept)
  refine ⟨k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u, grant⟩ := ask.allocate call.input.2.2.2.2 scratch
  obtain ⟨v, fill⟩ := grant.fill call start ask
  obtain ⟨w, move⟩ := fill.transfer call start ask grant
  obtain ⟨y, copy⟩ := move.copy (move.source call start ask grant fill) fill.limit
  obtain ⟨z, result⟩ := copy.finish call start ask grant fill move
  obtain ⟨f, find⟩ := result.find call copy size
  have held := result.kept
  rw [← find.mem] at held
  obtain ⟨g, request⟩ := find.reserve (support.after held) (equal.after held) fill.limit
  refine ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find,
    find.inputs size fill.limit, request, ?_⟩
  intro privateStack
  obtain ⟨b, allocation⟩ := request.allocate privateStack
  obtain ⟨s, run, mem, atStart⟩ := allocation.start request
    (allocation.view request find result call equal size)
  obtain ⟨t, done⟩ := atStart.finish call start ask grant fill move copy result find request
    allocation mem
  exact ⟨b, s, allocation, run, mem, atStart, t, done, done.code.trans reached.code,
    reached.restored done, reached.kept.trans done.kept⟩

/-- Further processing of each measured return preserves the two
original allocations and the scanner path chosen for those replies. -/
theorem RemovalScan.continueWith {before after : State → Prop}
    (path : RemovalScan hash signature j before)
    (more : ∀ {s t}, RemovalResult hash signature.data j s t → before t → after t) :
    RemovalScan hash signature j after := by
  obtain ⟨k, l, start, ask, go⟩ := path
  refine ⟨k, l, start, ask, fun scratch => ?_⟩
  obtain ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, again⟩ :=
    go scratch
  refine ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, view, t, done, rest⟩ := again privateStack
  exact ⟨b, s, answer, run, mem, view, t, done, more done rest⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
