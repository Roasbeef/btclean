import SailExecuteKeyLiteralReady

/-!
  # Reading the commitment from the locking bytes

  The tokenizer consumes the single-byte push and its twenty
  payload bytes at the original locking address. The next stack
  slot points to those bytes.

  Checked claims:
  * A paired step pushes the commitment without changing any of
    the earlier items or the constructor readback.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (ram ordinary)
open Spend (keyHashLength)
open EngineWitness.KeyHash (FromConstructor ReadyHash PushedHash expectedRead)
open Execute (PushReady)
open NewEngine (SliceAt)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token} {t z : State}

open private item from SailExecuteKeyClient

/-- The paired push stores the selected commitment with its measured
capacity, retaining the result from the hash callback. -/
theorem Locking.push (lock : Locking m i sig h)
    (before : ReadyHash m i sig h signature key t z)
    (size : h.length = 20) :
    ∃ w, Relation.ReflTransGen (PairedIn ram DupImages) z w ∧
      PushedHash m i sig h signature key z w ∧
      (FromConstructor m i sig h z.mem → FromConstructor m i sig h w.mem) := by
  obtain ⟨_, ready, items, start, ret, control⟩ := before
  have clear := EngineWitness.clear (i := 0) (n := 440) (by decide) (by decide)
  obtain ⟨_, _, _, _, _, success⟩ := lock.built
  obtain ⟨inside, parses, token⟩ := expectedRead size
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨tail, _, w, trace, done, saved, slots, preserved, _, effects, after⟩ :=
    PushReady.pushEffects (capacity := word 25) (token := ⟨20, h⟩) ready (.inr rfl)
      success lock.env lock.images lock.parser lock.context lock.code lock.dispatch
      lock.table clear EngineWitness.stackClear lock.frame lock.array
      (by decide) small inside parses token
      (by dsimp only; decide) (by dsimp only; decide)
      (show h.length ≤ 520 by omega)
  have next : 2 + (Script.Token.mk 20 h).byteSize = 23 := by
    simp [Script.Token.byteSize, Script.Token.lengthFieldSize, size]
  rw [next] at done tail
  have path := paired_segment ordinary dup_gap (lock.loaded ready.kept) trace
    (by rw [done.pc]; decide)
  refine ⟨w, path, ?_, fun fixed => fixed.commitment effects after⟩
  refine ⟨trace.mono allowed, done, items.keep done.kept slots (items.digest.push effects after),
    item saved, ?_, saved.2.1, tail.symm, start, ret, control.trans preserved⟩
  have header := saved.1
  change SliceAt _ _ _ (word h.length) _ at header
  rw [size] at header
  exact header

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Locking.push

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
