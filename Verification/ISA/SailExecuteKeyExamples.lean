import SailExecuteKeySpend
import BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-!
  # Paired dispatch for the two signed method-one examples

  Both fixtures use the third input, the same locking script and
  slightly different signature bytes. The path reaches OP_HASH160
  before any check of either signature.

  Checked claims:
  * Each example reaches the charged handler with its original
    transaction and both original script programs.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend.LegacyHashExample

set_option maxRecDepth 65536

/-- This example reaches the pinned hash opcode with the checked
return link, selected locking program, opcode index and charge. -/
def ExampleEntry (f : Fixture) : Prop :=
  ∃ w, Selected f.tx allCoins 2 f.input f.coin f.hash f.signature f.key w ∧
    w.pc = btcdRV64OpcodeHash160Base ∧ w.regs 1 = btcdRV64DispatchOpcodeBase + 2710 ∧
    readLE w.mem (EngineWitness.window 0 + 152) 8 = 1 ∧
    readLE w.mem (EngineWitness.window 0 + 160) 8 = 1 ∧
    readLE w.mem (EngineWitness.window 0 + 376) 8 = 2

private theorem exampleEntry {f : Fixture} (fields : AllFields f) : ExampleEntry f := by
  obtain ⟨⟨b, weight, member⟩, _, spent, _⟩ := fields
  obtain ⟨w, result⟩ := selected_of_weight weight member f.selected spent f.seq f.pk f.size
  exact ⟨w, result, result.paired.entry⟩

/-- The original and changed signatures both reach the paired hash
dispatch with their own transaction memory and scriptSig bytes. -/
theorem examples : ExampleEntry signedAll ∧ ExampleEntry invalidAll :=
  ⟨exampleEntry signedAll_fields, exampleEntry invalidAll_fields⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.examples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
