import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanFilled
import BtcLean.Impl.ISA.RV64.VerifyVectorPrepareBoolean

/-!
  # Publishing the result of comparing the key hash

  Checked claims:
  * The true branch stores one byte and the false branch publishes a null item.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {v w u : State}
  {one : Memory}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Either preparation path installs the allocated or null
pointers, performs the checked short copy and reaches publication. -/
theorem PreparedBoolean.vectorFill {ctx : LoopFrame}
    (prepared : PreparedBoolean hash signature key ptr address array s u)
    (pair : VectorAfterPair hash signature key ptr address array s ctx) (size : hash.length = 20) :
    ∃ v, Filled hash signature key ptr address array s v := by
  let bit := decide (Hash160.hash160 key = hash)
  obtain ⟨_, _, inv, _, _, state⟩ := pair
  obtain ⟨_, _, _, regs⟩ := state.regs
  have ⟨_, ⟨_, _, ready⟩, loaded, fixed, mem, saved⟩ := prepared
  obtain ⟨_, dest, slot, source, choice, _⟩ := ready
  have target : u.pc = coreRV64EvalScriptBase + (if bit then 6354 else 6356) ∧
      (if bit then u.regs 10 else u.regs 15) = booleanDestination bit := by
    change (if bit then _ else _) at dest
    by_cases h : bit = true <;>
      simpa only [booleanDestination, h, Bool.false_eq_true, ↓reduceIte] using dest
  obtain ⟨mapped, ex⟩ := loaded.interpreter size
  obtain ⟨w, start, pc, dst, src, one, length, pos, check, frame, written⟩ :=
    installBoolean mapped ex ((fixed.1 2 (by decide)).trans regs.1.1)
      slot source target.2 saved (loaded.boolean size bit)
  rw [← target.1] at start
  have current := loaded.trace start
  obtain ⟨v, stop, endPc, result, len, atSlot, same, keep, effect⟩ :=
    copyBoolean (current.interpreter size).1 ex dst src one length (current.trueByte size)
  rw [← pc] at stop
  have held := fixed.trans (frame.trans keep)
  refine ⟨v, ⟨u, prepared, start.trans stop⟩, endPc, result, len, atSlot.trans pos,
    same.trans (check.trans choice), held.2.trans inv, held.1, current.trace stop, ?_⟩
  rw [effect, written, mem]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
