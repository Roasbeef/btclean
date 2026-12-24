import BtcLean.Impl.ISA.RV64.EngineWitnessFlagPush

/-!
  # The RV64 flagged path compares the two HASH160 values

  The dispatcher charges EQUALVERIFY after the locking commitment
  push. Both checked removals and the comparison use the real key
  digest and the script bytes that this caller selected.

  Checked claims:
  * The locking script retains its zero code separator.
  * Both outcomes return to Step with the original constructor fields.
  * The checked comparison determines the verification branch.
  * The handler retains the supplied constructor fields.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State DisjointRead readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m first second third : Memory} {s u z a : State} {flags : Script.Flags}

/-- The direct commitment push and EQUALVERIFY dispatch lead to the
measured Boolean and the corresponding branch on this exact engine. -/
structure ComparedHash (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (s z a b c d e : State) : Prop where
  /-- The locking push adds the expected digest after the computed digest. -/
  push : CommitmentPush m sig hash signature key s z a
  /-- The dispatch has the flags and registers of the actual constructor. -/
  call : EqualCallFrom m (registers flags i (Script.payToPubKeyHashScript hash))
    sig hash signature key a b
  /-- The selected transaction, scripts and flags reach the equality handler. -/
  fixed : LockFields (window 0) (window 1) s.mem b.mem
  /-- The code separator still has the value set at script entry. -/
  reset : readLE b.mem (window 0 + 168) 8 = 0
  /-- The verification helper tests the comparison result. -/
  test : TestedEqual m sig hash signature key b c d e
  /-- The reached branch corresponds to the specified key hash comparison. -/
  branch : EqualBranch hash key e

private theorem controls {before after : Memory}
    (fixed : LockFields (window 0) (window 1) before after) :
    PushControl (window 0) before after := by
  refine ⟨fixed _ _ (prefixFixed 0 4 (by decide)), fixed _ _ (prefixFixed 82 1 (by decide)),
    fixed _ _ ?_⟩
  refine ⟨.inl ⟨392, by decide, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact DisjointRead.atOffsets _ (by decide)

/-- The charged equality dispatch tests the actual selected key digest
against the commitment without assuming that the two hashes differ. -/
theorem CommitmentPush.compare (push : CommitmentPush m sig hash signature key s z a)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ∃ b c d e, ComparedHash m flags i sig hash signature key s z a b c d e := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  have env := (DigestLayout.setupIn ok).1
  have image := DigestLayout.imageIn ok
  have clear := (objectsClear built apart).1
  obtain ⟨_, frame, array, _⟩ := Split.callsAt _ _ _ _ _ built
  obtain ⟨_, _, _, _, success⟩ := id built
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have inside : 23 < (Script.payToPubKeyHashScript hash).length := by
    rw [keyHashLength size]
    decide
  obtain ⟨before, mid, path, jump, last, pc, _, _, no, nil, val, stored,
      next, trace, same, ready⟩ :=
    push.after.nextStep ctx env images image (returnedFrame success).engine clear
      small inside (by decide)
  have byte : (Script.payToPubKeyHashScript hash)[23] = 136 := by
    have got := congrArg List.head? push.tail
    simpa [List.head?_drop, List.getElem?_eq_getElem inside] using got
  obtain ⟨b, steps, handler⟩ :=
    PushReady.equalVerify (r := registers flags i (Script.payToPubKeyHashScript hash))
      (capacity := word 25) ready (.inr rfl) (.of success) env images image ctx
      (DigestLayout.codeIn ok 26 rfl (by decide +kernel))
      (DigestLayout.codeIn ok 37 rfl (by decide +kernel)) (readable (by decide))
      clear stackClear frame array (by decide) (by decide) small inside byte
  have fixed := push.locked (same.trans stored) handler
  have call : EqualCallFrom m (registers flags i (Script.payToPubKeyHashScript hash))
      sig hash signature key a b :=
    ⟨⟨mid, next, ⟨before, mid, path, jump, last, rfl⟩, pc, no, nil, val, trace,
        ready, steps, handler⟩, handler.2.1.1, handler.2.1.2.1, handler.2.2.charged,
      push.operands (same.trans stored) handler size, s, built, controls fixed⟩
  have kept := handler.2.2.kept
  have code := (equalCodeIn ok).after kept
  have guard : readLE b.mem (0x6000 + 16) 8 = 0x7000 :=
    (kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
      (DigestLayout.guardIn ok)
  obtain ⟨_, first⟩ := call.commitment code guard
  obtain ⟨_, second⟩ := first.digestFrom call code guard
  obtain ⟨c, seen⟩ := second.compare call.2.2.2.2.1 code
  obtain ⟨d, placed⟩ := seen.placeFrom call code env
  obtain ⟨e, tested⟩ := placed.testFrom call code (verifyFieldsIn ok) guard
  refine ⟨b, c, d, e, push, call, fixed, ?_, tested, tested.branch⟩
  obtain ⟨⟨_, path, _, mem⟩, _⟩ := handler
  exact (chargeRead path (same.trans stored) mem _ _ (.inr ⟨rfl, rfl⟩)).trans push.reset

/-- Both verification outcomes return to Step on the same engine.
All fixed constructor fields survive the handler and its callees. -/
theorem ComparedHash.leave {b c d e : State}
    (test : ComparedHash m flags i sig hash signature key s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (left right : Memory) :
    ∃ y result, VerifiedEqual m sig hash signature key b c d e y left right ∧
      EqualReturns y result ∧ LockFields (window 0) (window 1) s.mem result.mem := by
  obtain ⟨y, done⟩ := test.test.finish test.branch left right
  obtain ⟨result, back⟩ := done.leaveFrom test.call
    (DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel)))
    (DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel)))
  refine ⟨y, result, done, back, ?_⟩
  obtain ⟨_, _, _, _, mem, _⟩ := back
  rw [mem]
  intro addr n read
  have fixed : FixedRead (window 0) (window 1) addr n := .inl read
  refine (done.higher _ _ (fixedSpan fixed) (fixed.apart ?_ ?_) fixed.away.2.2.1).trans
    (test.fixed _ _ read)
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
