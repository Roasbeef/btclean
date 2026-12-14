import BtcLean.Impl.ISA.X86.EngineWitnessHashPlace

/-!
  # HASH160 on the x86-64 btcd stack

  Checked claims:
  * For every choice of primitive scratch, the same two-push caller
    reaches the checked handler epilogue with both original entries
    and HASH160 of the second payload on top.
  * The opcode handler and its callers still have to return.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

/-- The real primitive requests, replies and checked transfers lead
to publication on the same stack. The continuation starts there. -/
def HashThroughIn (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (next : State → Prop) : Prop :=
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v s, writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
        SumAt m sig signature key u v s ∧
        ∀ third, ∃ out mid ret post, sumReply third s = some out ∧
          AfterSum m sig signature key u s out ∧ AfterRipemd m sig signature key u out mid ∧
          AfterHash m sig signature key u mid ret ∧ PlacedHash ret post ∧
          PublishedStack m post.mem sig signature key ∧ next post

/-- The stock caller loads the ordered scripts and code over zero-filled gaps. -/
def HashThrough (i count : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (next : State → Prop) : Prop :=
  HashThroughIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key next

/-- The same execution can be continued from its concrete publication state. -/
theorem HashThroughIn.continueWith {P Q : State → Prop}
    (run : HashThroughIn m i sig h signature key P)
    (step : ∀ ret post, PlacedHash ret post →
      PublishedStack m post.mem sig signature key → P post → Q post) :
    HashThroughIn m i sig h signature key Q := by
  obtain ⟨u, start, req, responses⟩ := run
  refine ⟨u, start, req, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := responses first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter, last⟩ := next second
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, mid, ret, post, sum, done, resumed, returned, placed, stack, more⟩ := last third
  exact ⟨out, mid, ret, post, sum, done, resumed, returned, placed, stack,
    step ret post placed stack more⟩

/-- The original caller can continue from the identical publication state. -/
theorem HashThrough.continueWith {P Q : State → Prop}
    (run : HashThrough i count sig h signature key P)
    (step : ∀ ret post, PlacedHash ret post →
      PublishedStack (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
        post.mem sig signature key → P post → Q post) :
    HashThrough i count sig h signature key Q :=
  HashThroughIn.continueWith run step

/-- The public key digest occupies the third slot at the handler epilogue. -/
def HashPublished (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  HashThrough i count sig h signature key fun _ => True

/-- The selected caller retains both original pushes and the newly
published twenty-byte HASH160 of the second one. -/
theorem hashPublished (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashPublished i count sig h signature key := by
  have ok := DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses (unlock.pairLength.trans (by decide))
  obtain ⟨u, run, request, returns⟩ := hashReturned valid fit unlock size
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter, last⟩ := next second
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, mid, ret, sum, done, resumed, returned⟩ := last third
  obtain ⟨_, _, ready, held⟩ := prev.upper run
  have links := ready.links.afterHash (held.trans (returned.upper after enter done resumed))
  obtain ⟨post, placed⟩ := returned.place (DigestLayout.setup ok)
    (DigestLayout.code ok 31 rfl (by decide +kernel)) links
  refine ⟨out, mid, ret, post, sum, done, resumed, returned, placed, ?_, trivial⟩
  rw [placed.memory]
  exact returned.held.data.publish src links returned.digest

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
