import SailExecuteKeyCheckReady

/-!
  # The paired RV64 call to opcodeCheckSig

  At cursor 24 the actual byte 172 identifies the handler.
  Use the same paired tokenizer and dispatcher as for the
  preceding opcode and retain the complete return link.

  Checked claims:
  * The last locking byte charges the fourth operation. The call
    preserves the signature and key at stack indices zero and one.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live permissions)
open PushFixture (ram ordinary)
open Spend (keyHashLength)
open Execute (PushReady AtCheckSig)
open EngineWitness.KeyHash (CheckReady CheckSigCall)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {result z : State}

/-- The trace entering the final handler keeps both the checked
instruction path and its paired execution under the same RAM. -/
theorem Locking.checkDispatch (lock : Locking m i sig h)
    (check : CheckReady m i sig h signature key result z)
    (last : z.mem (0x9000 + word 24) = 172) (size : h.length = 20) :
    ∃ a, Relation.ReflTransGen (PairedIn ram DupImages) z a ∧
      CheckSigCall m i sig h signature key z a := by
  obtain ⟨_, ready, first, second, start, ret, control⟩ := check
  have clear := EngineWitness.clear (i := 0) (n := 440) (by decide) (by decide)
  obtain ⟨_, _, _, _, _, success⟩ := lock.built
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have inside : 24 < (Script.payToPubKeyHashScript h).length := by
    rw [keyHashLength size]
    decide
  have byte : (Script.payToPubKeyHashScript h)[24] = 172 := by
    rw [ready.kept.byte lock.context.backing lock.context.outside.1 inside,
      lock.context.contents 24 inside] at last
    exact UInt8.toBitVec_inj.mp last
  obtain ⟨a, trace, narrow⟩ := PushReady.checkSig (capacity := word 25) ready (.inr rfl)
    success lock.env lock.images lock.parser lock.context lock.code lock.dispatch lock.table
    clear EngineWitness.stackClear lock.frame lock.array (by decide) (by decide) small inside byte
  have paired := paired_segment ordinary dup_gap (lock.loaded ready.kept) trace
    (by rw [narrow.2.1.1]; decide)
  have call : AtCheckSig permissions live m old (EngineWitness.window 0)
      (EngineWitness.window 2) 0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript h)
      24 25 2 4 3 z a := by
    obtain ⟨⟨t, read, step, saved⟩, entry, held⟩ := narrow
    exact ⟨⟨t, readPath read, step.mono allowed, saved⟩, entry, handlerFrame held⟩
  have saved := call.2.2
  exact ⟨a, paired, trace.mono allowed, call, call.2.1.1, call.2.1.2.1, saved.charged,
    first.keep saved.previous (by decide) saved.kept,
    second.keep saved.previous (by decide) saved.kept, start, ret, control.trans saved.control⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Locking.checkDispatch

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
