import BtcLean.Impl.ISA.X86.EngineWitnessFlagEqual
import BtcLean.Impl.ISA.Spend.ZeroKeyPush
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyNext

/-!
  # The actual x86-64 comparison with HASH160 of the empty key

  The locking script supplies its own literal. The compared stack
  entries come from the checked hash publication and literal push.

  Checked claims:
  * The equality test compares the two actual twenty-byte spans.
  * Its measured returns preserve the original engine fields.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m first second third : Memory} {s u z : State} {flags : Script.Flags}

/-- The measured digest is compared with the actual locking
commitment while both original items remain in place. -/
theorem ReturnedZeroKeyHash.compareZeroKey
    (run : ReturnedZeroKeyHash m sig hash signature op s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature op) (size : hash.length = 20) :
    ∃ a b c d e, ComparedHash m sig hash signature ⟨op, []⟩ s z a b c d e := by
  obtain ⟨src, ctx⟩ := installedInputsZeroKey seq size ok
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
  have compared : ComparisonAt sig hash signature ⟨op, []⟩ b c :=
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

/-- The two checked comparison returns preserve the original
engine and script headers for every initial signature push. -/
theorem ComparedHash.leaveZeroKey {a b c d e : State}
    (test : ComparedHash m sig hash signature ⟨op, []⟩ s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature op) (left right : Memory) :
    ∃ y result, VerifiedEqual m sig hash signature ⟨op, []⟩ e y left right ∧
      EqualReturns y result ∧ LockFields (window 0) (window 1) s.mem result.mem := by
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) seq.parses (seq.length.trans (by decide))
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

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
