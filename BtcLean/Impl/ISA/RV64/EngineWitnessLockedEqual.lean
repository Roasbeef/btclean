import BtcLean.Impl.ISA.RV64.EngineWitnessLockedHash
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualLoaded

/-!
  # The fixed RV64 engine through the fourth stack slot

  Checked claims:
  * Returning from HASH160 and entering the direct push increments
    only the locking opcode index.
  * The push, the depth check and EQUALVERIFY dispatch reach the
    linked handler with the same transaction and script headers.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The fourth slot was pushed in the locking script. Dispatching
EQUALVERIFY now preserves the constructor's fixed fields through
the same checked steps that supplied the two comparison operands. -/
theorem equalHolding (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    EqualThroughIn m i sig h signature key (fun v => FromConstructor m i sig h v.mem) := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  have env := (DigestLayout.setupIn ok).1
  have image := DigestLayout.imageIn ok
  have code := DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel))
  have jump := DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel))
  apply HashThroughIn.continueWith (hashStepHolding valid fit unlock size ok)
  rintro _ _ _ _ ⟨t, placed, fixed⟩
  obtain ⟨z, ready, stored⟩ := placed.advanceStore env images image ctx size
  obtain ⟨w, pushed, keep⟩ := ready.pushHolding env images image ctx code jump size
  obtain ⟨v, call, next⟩ := pushed.dispatchHolding env images image ctx code jump size
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _⟩ := id call
  have kept := entry.2.2.kept
  refine ⟨t, z, w, v, placed, ready, pushed, call, (equalCodeIn ok).after kept,
    (kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
      (DigestLayout.guardIn ok), next (keep ?_)⟩
  rw [stored]
  exact fixed.index _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
