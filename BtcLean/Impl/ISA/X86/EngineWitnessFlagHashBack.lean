import BtcLean.Impl.ISA.X86.EngineWitnessFlagLinks

/-!
  # The x86-64 flagged hash handler returns to Step

  The SHA-256, RIPEMD-160 Write and Sum services read the selected
  input and can each choose different lower-stack contents. The
  linked wrappers publish their result above the two original slots.

  Checked claims:
  * The hash of the original key reaches the stack after OP_0.
  * Every choice of the three scratch memories returns to Step with
    nil error and HASH160 of the second item in the third slot.
  * The published stack and the constructor fields remain readable.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate prior priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s u : State}

/-- The reached SHA-256 request, explicit service calls and checked
wrapper returns publish the original key's HASH160 and resume Step. -/
structure ReturnedHash (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s u : State) (first second third : Memory) (z : State) : Prop where
  /-- The original constructor and Execute path supplied the SHA input. -/
  start : ReachedSha m sig hash signature key s u
  /-- All three services and the checked instructions use a single sequence of states. -/
  path : ∃ back t w v a out mid ret post, shaReply first u = some back ∧
    WriteAt m sig signature key u back t w ∧ writeReply second w = some v ∧
    AfterWrite m sig signature key u w v ∧ SumAt m sig signature key u v a ∧
    sumReply third a = some out ∧ AfterSum m sig signature key u a out ∧
    AfterRipemd m sig signature key u out mid ∧ AfterHash m sig signature key u mid ret ∧
    PlacedHash ret post ∧ HashBack post z
  /-- The handler published the digest above the original signature and key. -/
  stack : PublishedStack m z.mem sig signature key
  /-- The handler preserved both constructor objects outside the depth field. -/
  held : ∀ a n, RV64.Span (prior 4) a n → DisjointRead 0x7000 hashScratch a n →
    DisjointRead (window 0 + 296) 8 a n → DisjointRead (StackPush.slot (window 2) 2) 24 a n →
    readLE z.mem a n = readLE u.mem a n
  /-- Both constructor objects keep their fixed fields. -/
  fixed : LockFields (window 0) (window 1) s.mem z.mem

/-- For either initial push, both hashes return the original
key digest to the measured stack for every service scratch. -/
theorem ReachedSha.finishHashInitial
    (run : ReachedSha m sig hash signature key s u)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) (first second third : Memory) :
    ∃ z, ReturnedHash m sig hash signature key s u first second third z := by
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) seq.parses (seq.pairLength.trans (by decide))
  obtain ⟨back, reply, returned⟩ := run.serveInitial src seq first
  obtain ⟨t, call⟩ := returned.arrive src (ripemdCodeIn ok)
    (ok.readField (i := 6) rfl) (DigestLayout.parserIn ok)
  obtain ⟨w, write⟩ := call.toWrite src
  obtain ⟨v, yes, after⟩ := write.finish src second
  obtain ⟨a, enter⟩ := after.toSum write.2.1 src
  obtain ⟨out, sum, done⟩ := enter.finish src third
  obtain ⟨mid, resumed⟩ := done.leave enter.1 src
  obtain ⟨ret, hashed⟩ := resumed.leave src
  have kept := write.preserve.trans (hashed.upper after enter done resumed)
  have links := run.links.afterHash kept
  obtain ⟨post, placed⟩ := hashed.place (DigestLayout.setupIn ok)
    (DigestLayout.codeIn ok 31 rfl (by decide +kernel)) links
  have stack : PublishedStack m post.mem sig signature key := by
    rw [placed.memory]
    exact hashed.held.data.publish src links hashed.digest
  obtain ⟨z, finished, delivered⟩ := placed.leave stack
    (DigestLayout.codeIn ok 31 rfl (by decide +kernel)) (DigestLayout.dispatchCodeIn ok)
  have held (a : Word) (n : Nat) (range : RV64.Span (prior 4) a n)
      (area : DisjointRead 0x7000 hashScratch a n) (depth : DisjointRead (window 0 + 296) 8 a n)
      (item : DisjointRead (StackPush.slot (window 2) 2) 24 a n) :
      readLE z.mem a n = readLE u.mem a n := by
    rw [finished.memory, placed.memory]
    exact (publishedRead range depth item _).trans (kept _ _ range area)
  refine ⟨z, run, ⟨back, t, w, v, a, out, mid, ret, post, reply, write, yes, after, enter,
    sum, done, resumed, hashed, placed, finished⟩, delivered, held, ?_⟩
  intro ptr n read
  have fixed : FixedRead ptr n := .inl read
  have range : RV64.Span (prior 4) ptr n :=
    fixed.held (priorSpan (by decide)) (priorSpan (by decide))
  refine (held _ _ range (fixed.apart ?_ ?_) fixed.dup.2.2.2.2.2.1 (fixed.apart ?_ ?_)).trans
    (run.fixed _ _ read)
  all_goals exact separate (by decide) (by decide) (by decide)

/-- On every choice of service scratch memories, the hash opcode
returns to the original Step with nil error and the computed digest. -/
theorem ReachedSha.finishHash (run : ReachedSha m sig hash signature key s u)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (first second third : Memory) :
    ∃ z, ReturnedHash m sig hash signature key s u first second third z := by
  exact ReachedSha.finishHashInitial run ok (.inl seq) first second third

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
