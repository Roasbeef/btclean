import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyDecisionReach
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyExample

/-!
  # The two x86-64 examples take distinct legacy hash branches

  The selected index and output count are identical. Each method is
  taken from the last byte of its own unlocking signature. The checked
  choices retain the entire spent amount and the complete method word.

  Checked claims:
  * The singleton reaches the special result block at +2143.
  * The maximum-size push reaches the ordinary hash writer at +171.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.EvalImages
open Spend.LegacyHashExample (Fixture singleton bulk singleton_fields bulk_fields)
open Eval.LegacyHash (destination)

set_option maxRecDepth 65536

/-- A linked path for this input reaches the decision with the
spent amount and the full method word available. -/
def AtDecision (f : Fixture) (method : UInt8) (d : State) : Prop :=
  ∃ ptr address array v u t,
    LegacyDecision f.tx 2 f.coin f.hash f.signature.data f.key.data
      ptr address array method v u t d

/-- Each example reaches the branch chosen by its own signature
byte and output count. The spent amount still occupies eight bytes. -/
theorem decision (f : Fixture) {method : UInt8}
    (last : f.signature.data.getLast? = some method) :
    ∃ d, AtDecision f method d ∧
      d.pc = coreAMD64SignatureHashBase + destination method 2 f.tx.body.outputs.val.length ∧
      readLE d.mem (d.regs 9) 8 = f.coin.output.value.toBitVec ∧
      (readLE d.mem (d.regs 4 + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32 := by
  obtain ⟨t, ptr, address, array, v, u, entry⟩ := reaches f last
  obtain ⟨d, h⟩ := entry.branch f.limits f.selected
  refine ⟨d, ⟨ptr, address, array, v, u, t, h⟩, h.choice.pc,
    (h.fields f.limits f.selected f.size (f.seq.bounds f.signature (by simp)).2).2.2, ?_⟩
  rw [h.choice.top]
  exact h.arguments.2.2.2.2.2.2.1

/-- The singleton reaches the missing-output handler with the full 0x83 type. -/
theorem singleton_branch :
    ∃ d, AtDecision singleton 0x83 d ∧ d.pc = coreAMD64SignatureHashBase + 2143 ∧
      readLE d.mem (d.regs 9) 8 = 0x123456789abcd ∧
      (readLE d.mem (d.regs 4 + 44) 4).truncate 32 = 0x83 :=
  decision singleton (method := 0x83) (by rw [singleton_fields.1]; rfl)

/-- The bulk copy reaches the ordinary writer with the full 0x81 type. -/
theorem bulk_branch :
    ∃ d, AtDecision bulk 0x81 d ∧ d.pc = coreAMD64SignatureHashBase + 171 ∧
      readLE d.mem (d.regs 9) 8 = 0x123456789abcd ∧
      (readLE d.mem (d.regs 4 + 44) 4).truncate 32 = 0x81 :=
  decision bulk bulk_fields.2.1

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample
