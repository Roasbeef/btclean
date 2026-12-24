import BtcLean.Impl.ISA.Spend.ScriptAnswer

/-!
  # The key push of a key script

  Checked claims:
  * The push is OP_0, a direct push or an explicit PUSHDATA.
  * One byte follows the push.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {script : List UInt8} {key : Token}

/-- The key push is a data push or OP_0. -/
theorem KeyScript.kind (lock : KeyScript script key) :
    (1 ≤ key.opcode.toNat ∧ key.opcode.toNat ≤ 78) ∨ key = ⟨0, []⟩ := by
  have opcode := lock.2.2.1
  obtain ⟨tail, -, parsed⟩ := lock.read
  by_cases zero : key.opcode = 0
  · right
    rw [zero] at parsed
    exact (Prod.mk.inj (Option.some.inj parsed)).1.symm
  · left
    have : key.opcode.toNat ≠ 0 := fun h => zero (UInt8.toNat_inj.mp h)
    omega

/-- OP_CHECKSIG is the only byte after the push. -/
theorem KeyScript.size (lock : KeyScript script key) : key.byteSize + 1 = script.length := by
  have := lock.1
  rw [Parses, lock.2.1] at this
  simpa [Token.byteSize, Token.lengthFieldSize] using this

end BtcLean.Impl.ISA.Spend
