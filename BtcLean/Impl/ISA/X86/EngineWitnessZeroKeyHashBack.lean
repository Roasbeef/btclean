import BtcLean.Impl.ISA.X86.EngineWitnessFlagHashBack
import BtcLean.Impl.ISA.Spend.ZeroKeyPush
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyShaReply

/-!
  # The empty x86-64 key's HASH160 reaches Step

  Checked claims:
  * The measured calls and the three explicit services publish the
    digest of the empty list above the two original items.
  * The checked return keeps the constructor fields and caller frame.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate prior priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m : Memory} {s u : State}

/-- The reached SHA-256 request, explicit service calls and checked
wrapper returns publish the empty key's HASH160 and resume Step. -/
structure ReturnedZeroKeyHash (m : Memory) (sig hash : List UInt8) (signature : Script.Token)
    (op : UInt8)
    (s u : State) (first second third : Memory) (z : State) : Prop where
  /-- The original constructor and Execute path supplied the SHA input. -/
  start : ReachedSha m sig hash signature ⟨op, []⟩ s u
  /-- All three services and the checked instructions use a single sequence of states. -/
  path : ∃ back t w v a out mid ret post, zeroKeyShaReply first u = some back ∧
    WriteAt m sig signature ⟨op, []⟩ u back t w ∧ writeReply second w = some v ∧
    AfterWrite m sig signature ⟨op, []⟩ u w v ∧ SumAt m sig signature ⟨op, []⟩ u v a ∧
    sumReply third a = some out ∧ AfterSum m sig signature ⟨op, []⟩ u a out ∧
    AfterRipemd m sig signature ⟨op, []⟩ u out mid ∧
    AfterHash m sig signature ⟨op, []⟩ u mid ret ∧
    PlacedHash ret post ∧ HashBack post z
  /-- The handler published the digest above the original signature and key. -/
  stack : PublishedStack m z.mem sig signature ⟨op, []⟩
  /-- The handler preserved both constructor objects outside the depth field. -/
  held : ∀ a n, RV64.Span (prior 4) a n → DisjointRead 0x7000 hashScratch a n →
    DisjointRead (window 0 + 296) 8 a n → DisjointRead (StackPush.slot (window 2) 2) 24 a n →
    readLE z.mem a n = readLE u.mem a n
  /-- Both constructor objects keep their fixed fields. -/
  fixed : LockFields (window 0) (window 1) s.mem z.mem

/-- For every choice of service scratch, the second push's zero length
selects the empty service. The wrapper returns the digest to Step and
preserves the signature and empty key. -/
theorem ReachedSha.finishHashZeroKey
    (run : ReachedSha m sig hash signature ⟨op, []⟩ s u)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature op) (first second third : Memory) :
    ∃ z, ReturnedZeroKeyHash m sig hash signature op s u first second third z := by
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) seq.parses (seq.length.trans (by decide))
  obtain ⟨back, reply, returned⟩ := run.serveZeroKey src first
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
  have stack : PublishedStack m post.mem sig signature ⟨op, []⟩ := by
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

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
