import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicRV64
import BtcLean.Impl.ISA.Spend.LegacyHashInvalidPair

/-!
  # RV64 btcd rejects the invalid missing-output SINGLE input

  Checked claims:
  * Both parser calls succeed before the measured ECDSA failure.
  * The public Execute RET delivers error ten and zero depth.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script KeyHashFixture BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- The matching key and strict DER both parse, yet the failed ECDSA
equation forces a public rejection with every allowed scratch choice. -/
theorem invalidSingle_executeRV64 :
    let f := invalidSingle
    RVLegacyExecute f.tx 2 f.input f.hash f.signature f.key 0x83 false := by
  obtain ⟨passed, last, single, missing, _, _⟩ := invalidSingle_fields
  have spent : invalidCoins[2]? = some invalidSingle.coin := rfl
  have run := rvLegacyExecute invalidSingle.limits rfl invalidSingle.selected spent
    invalidSingle.seq invalidSingle.pk invalidSingle.size invalidSingle.same passed
    last single missing
  rw [invalidSingle_rejects] at run
  exact run

/-- One checked execution returns to the original caller with a
non-nil interface, error ten and no remaining stack items. -/
theorem invalidSingle_publicRV64 :
    let f := invalidSingle
    scriptCheck .none invalidCoins 2 f.tx = false ∧
      ∃ t, RVExecutePath f.tx 2 f.input f.hash f.signature f.key 0x83 false t ∧
        t.pc = 0x5000 ∧ t.regs 2 = old + 200 ∧ t.regs 27 = 0x6000 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 ≠ 0 ∧
        Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
        ErrorAt t.mem (t.regs 11) 10 0x5ae763 44 ∧
        readLE t.mem (window 0 + 296) 8 = 0 ∧ (t.regs 10 == 0) = false := by
  obtain ⟨t, path, ⟨pc, top, thread, reply, depth, _, test⟩, _⟩ :=
    RVLegacyExecute.witness invalidSingle_executeRV64 invalidSingle_fields.1.1
  exact ⟨invalidSingle_rejects, t, path, pc, top, thread, reply.1, reply.2.1, reply.2.2.1,
    reply.2.2.2, depth, test⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
