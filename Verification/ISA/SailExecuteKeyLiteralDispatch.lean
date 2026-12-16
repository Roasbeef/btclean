import SailExecuteKeyLiteralHandler

/-!
  # Following the locking commitment into OP_EQUALVERIFY

  Step advances the opcode ordinal a second time. The unconsumed
  locking bytes then select the charged handler. Keep the two
  operands and transaction fields at this exact call.

  Checked claims:
  * The paired loop reaches the linked OP_EQUALVERIFY handler
    without changing the four operand slots.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live permissions)
open PushFixture (ram ordinary)
open Spend (keyHashLength)
open EngineWitness.KeyHash (FromConstructor PushedHash EqualCall)
open Execute (PushReady AtEqualVerify PushControl)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token} {w z : State}

/-- After pushing the commitment, Step and the charged dispatch reach
the actual equality handler in both execution models. -/
theorem Locking.equalDispatch (lock : Locking m i sig h)
    (pushed : PushedHash m i sig h signature key z w) (size : h.length = 20) :
    ∃ u v, Advanced w u ∧ Relation.ReflTransGen (PairedIn ram DupImages) u v ∧
      EqualCall m i sig h signature key w v ∧
      (FromConstructor m i sig h w.mem → FromConstructor m i sig h v.mem) := by
  obtain ⟨_, after, _, _, _, _, tail, start, ret, control⟩ := id pushed
  have clear := EngineWitness.clear (i := 0) (n := 440) (by decide) (by decide)
  obtain ⟨_, _, _, _, _, success⟩ := lock.built
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have inside : 23 < (Script.payToPubKeyHashScript h).length := by
    rw [keyHashLength size]
    decide
  obtain ⟨u, advance, same, ready⟩ := lock.advance after size (by decide) (by decide)
  obtain ⟨mid, path, pc, no, nil, val, run, _⟩ := id advance
  have byte : (Script.payToPubKeyHashScript h)[23] = 136 := by
    have got := congrArg List.head? tail
    simpa [List.head?_drop, List.getElem?_eq_getElem inside] using got
  obtain ⟨v, trace, narrow⟩ := PushReady.equalVerify (capacity := word 25) ready (.inr rfl)
    success lock.env lock.images lock.parser lock.context lock.code lock.dispatch lock.table
    clear EngineWitness.stackClear lock.frame lock.array (by decide) (by decide) small inside byte
  have paired := paired_segment ordinary dup_gap (lock.loaded ready.kept) trace
    (by rw [narrow.2.1.1]; decide)
  have call : AtEqualVerify permissions live m old (EngineWitness.window 0)
      (EngineWitness.window 2) 0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript h)
      23 25 4 3 2 u v := by
    obtain ⟨⟨t, read, step, saved⟩, entry, held⟩ := narrow
    exact ⟨⟨t, readPath read, step.mono allowed, saved⟩, entry, handlerFrame held⟩
  have keep (start : FromConstructor m i sig h w.mem) : FromConstructor m i sig h v.mem := by
    obtain ⟨_, read, _, mem⟩ := call.1
    have fixed : FromConstructor m i sig h u.mem := by
      rw [same]
      exact start.index _
    exact fixed.charge read mem
  refine ⟨u, v, advance, paired, ?_, keep⟩
  refine ⟨⟨mid, u, path, pc, no, nil, val, run, ready, trace.mono allowed, call⟩,
    call.2.1.1, call.2.1.2.1, call.2.2.charged, pushed.operands same call size,
    start, ret, (control.trans ?_).trans call.2.2.control⟩
  rw [same]
  exact PushControl.ordinalStore ..

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Locking.equalDispatch

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
