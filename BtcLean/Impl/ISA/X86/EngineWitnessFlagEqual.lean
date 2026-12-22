import BtcLean.Impl.ISA.X86.EngineWitnessFlagNext
import BtcLean.Impl.ISA.X86.EngineWitnessFlagSeparator

/-!
  # The x86-64 flagged path compares the two HASH160 values

  Resume the original Step after HASH160 and follow the locking
  script's direct commitment push. The next dispatch charges
  EQUALVERIFY with the measured and expected bytes in adjacent slots.

  Checked claims:
  * The digest comparison preserves a leading nil signature.
  * The locking script retains its zero code separator.
  * Both outcomes return to Step with the original constructor fields.
  * The checked calls reach the comparison and test its actual Boolean.
  * The original constructor fields survive the push and dispatch.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m first second third : Memory} {s u z : State} {flags : Script.Flags}

/-- The returned hash path pushes the commitment, dispatches the
comparison and tests the Boolean produced by the two actual items. -/
structure ComparedHash (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s z a b c d e : State) : Prop where
  /-- Step advances to the commitment, pushes it and dispatches EQUALVERIFY. -/
  push : ∃ v w, CheckedTrace permissions z v ∧
    PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript hash) 2 25 3 2 2 v ∧
    HashItems v.mem sig signature key ∧ PushedHash m sig hash signature key v w ∧
    CheckedTrace permissions w a ∧
    PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript hash) 23 25 4 3 2 a ∧ HashOperands a.mem sig hash signature key
  /-- The dispatcher reaches the actual equality handler. -/
  call : EqualCall m sig hash signature key a b
  /-- The selected transaction, scripts and flags reach the equality handler. -/
  fixed : LockFields (window 0) (window 1) s.mem b.mem
  /-- The code separator still has the value set at script entry. -/
  reset : readLE b.mem (window 0 + 168) 8 = 0
  /-- The verification helper tests the comparison result. -/
  test : TestedEqual m sig hash signature key b c d e
  /-- The reached branch corresponds to the specified key hash comparison. -/
  branch : EqualBranch hash key e

/-- The measured digest is compared with the actual locking
commitment while the first item remains in place. -/
theorem ReturnedHash.compareInitial
    (run : ReturnedHash m sig hash signature key s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ a b c d e, ComparedHash m sig hash signature key s z a b c d e := by
  obtain ⟨src, ctx⟩ := installedInputsInitial seq size ok
  have env := DigestLayout.setupIn ok
  have code := DigestLayout.executeCodeIn ok
  have parser := DigestLayout.parserIn ok
  have dispatch := DigestLayout.dispatchCodeIn ok
  have origin := run.origin built
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, back⟩ := run.path
  obtain ⟨v, trace, ready, items, start⟩ :=
    back.againFramed run.stack (run.context built ok ctx) src code size
  obtain ⟨w, pushed⟩ := origin.push ready items env code parser src ctx dispatch size
  obtain ⟨a, via, again, operands, next⟩ :=
    origin.equalReadyFramed ready pushed env code parser src ctx size
  obtain ⟨b, call⟩ := origin.enterEqual again operands env code parser src ctx dispatch
    (equalCodeIn ok) (ok.readField (i := 6) rfl) pushed.2.2.2.1 size
  obtain ⟨_, _, read, _, jump, _, handler⟩ := call.1
  obtain ⟨p, both⟩ := call.both (DigestLayout.codeIn ok 39 rfl (by decide +kernel))
  obtain ⟨c, test⟩ := both.compare call.2.2.2.2.2.2.2.1
  have compared : ComparisonAt sig hash signature key b c :=
    ⟨test, test.main call.2.2.2.2.2.1, test.readback call src ctx size⟩
  obtain ⟨d, placed⟩ := compared.placeIn ok call src
  obtain ⟨e, tested⟩ := placed.testIn ok src
  have held : ∀ addr n, FixedRead addr n → readLE b.mem addr n = readLE z.mem addr n := by
    intro addr n fixed
    obtain ⟨slot, frame, main, index, tok, depth, _⟩ := fixed.dup
    rw [handler.memory]
    exact ((frame.storeField 128 8 (by decide)).read_store _ _).trans
      ((fixed.counted read jump).trans ((start.trans next) _ _ slot main index tok depth))
  exact ⟨a, b, c, d, e, ⟨v, w, trace, ready, items, pushed, via, again, operands⟩,
    call, fun addr n keep => (held _ _ (.inl keep)).trans (run.fixed addr n keep),
    (held _ _ (.inr ⟨rfl, rfl⟩)).trans run.reset, tested,
    tested.branch (equalCodeIn ok) (verifyFieldsIn ok)⟩

/-- Resuming the original Step produces the comparison of the key's
HASH160 with the commitment in the selected locking script. -/
theorem ReturnedHash.compare (run : ReturnedHash m sig hash signature key s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ a b c d e, ComparedHash m sig hash signature key s z a b c d e := by
  exact ReturnedHash.compareInitial run built ok (.inl seq) size

/-- The two checked comparison returns preserve the original
engine and script headers for either signature form. -/
theorem ComparedHash.leaveInitial {a b c d e : State}
    (test : ComparedHash m sig hash signature key s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) (left right : Memory) :
    ∃ y result, VerifiedEqual m sig hash signature key e y left right ∧
      EqualReturns y result ∧ LockFields (window 0) (window 1) s.mem result.mem := by
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) seq.parses (seq.pairLength.trans (by decide))
  obtain ⟨y, ret⟩ := test.test.resume test.branch (equalCodeIn ok) (verifyFieldsIn ok)
    (DigestLayout.dropCodeIn ok) left right
  have done := test.test.finish ret src
  obtain ⟨result, back⟩ := done.leave test.test test.call (DigestLayout.dispatchCodeIn ok)
  refine ⟨y, result, done, back, ?_⟩
  rw [back.memory]
  intro addr n read
  have fixed : FixedRead addr n := .inl read
  refine (done.higher test.test _ _ (fixed.held (priorSpan (by decide)) (priorSpan (by decide)))
    (fixed.apart ?_ ?_) fixed.dup.2.2.2.2.2.1).trans (test.fixed _ _ read)
  all_goals exact separate (by decide) (by decide) (by decide)

/-- Both verification outcomes return to Step on the same engine.
All fixed constructor fields survive the handler and its callees. -/
theorem ComparedHash.leave {a b c d e : State}
    (test : ComparedHash m sig hash signature key s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (left right : Memory) :
    ∃ y result, VerifiedEqual m sig hash signature key e y left right ∧
      EqualReturns y result ∧ LockFields (window 0) (window 1) s.mem result.mem := by
  exact ComparedHash.leaveInitial test ok (.inl seq) left right

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
