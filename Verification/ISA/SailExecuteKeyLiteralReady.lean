import SailExecuteKeyLiteralAdvance

/-!
  # The paired entry to the 20-byte locking push

  The digest slot and the earlier transaction readback must survive
  the ordinal store. Keep the ordinary interpreter statement at
  the same paired entry.

  Checked claims:
  * The paired Step reaches ordinal two with all three stack items
    and the original constructor fields.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (separate)
open EngineWitness.KeyHash (FromConstructor AfterPublication ReadyHash)
open Execute (PushControl)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token} {t c : State}

/-- The HASH160 return reaches the 20-byte data push with the same
signature, key and digest and a paired return through the loop. -/
theorem Locking.ready (lock : Locking m i sig h)
    (post : AfterPublication m i sig h signature key c t)
    (size : h.length = 20) :
    ∃ z, Advanced t z ∧ ReadyHash m i sig h signature key t z ∧
      (FromConstructor m i sig h t.mem → FromConstructor m i sig h z.mem) := by
  obtain ⟨_, stack, after, q, origin, kept⟩ := post
  obtain ⟨start, _, _, ret, _, _, _, _, _, _, _, _, _, _, control, _⟩ := origin
  obtain ⟨z, path, same, ready⟩ := lock.advance after size (by decide) (by decide)
  obtain ⟨mid, passed, pc, no, nil, val, trace, _⟩ := id path
  have sep : DisjointRead (EngineWitness.window 0) 440 (EngineWitness.window 2)
      (24 * 1003) := separate (by decide) (by decide) (by decide)
  refine ⟨z, path, ?_, fun fixed => ?_⟩
  · refine ⟨⟨mid, passed, pc, no, nil, val, trace⟩,
      ready, stack.items.keep ready.kept ?_ ?_, start, ret,
      (control.trans kept.control).trans ?_⟩
    · rw [same]
      exact Execute.priorSlots_index sep (by decide) _ _
    · rw [same]
      exact stack.items.digest.advance _
    rw [same]
    exact PushControl.ordinalStore ..
  rw [same]
  exact fixed.index _

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Locking.ready

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
