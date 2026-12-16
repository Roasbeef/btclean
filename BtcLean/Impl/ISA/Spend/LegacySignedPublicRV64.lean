import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicRV64
import BtcLean.Impl.ISA.Spend.LegacyHashParsedSignature

/-!
  # RV64 btcd accepts the signed missing-output SINGLE input

  Checked claims:
  * The actual condition pop consumes one, leaving its byte intact.
  * The public Execute RET delivers nil and zero depth.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script KeyHashFixture BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- The signed third input produces a nil Execute result with every
allowed private scratch choice. -/
theorem signedSingle_executeRV64 :
    let f := signedSingle
    RVLegacyExecute f.tx 2 f.input f.hash f.signature f.key 0x83 true := by
  obtain ⟨passed, last, single, missing⟩ := signedSingle_fields
  have spent : signedCoins[2]? = some signedSingle.coin := rfl
  have run := rvLegacyExecute signedSingle.limits rfl signedSingle.selected spent
    signedSingle.seq signedSingle.pk signedSingle.size signedSingle.same passed
    last single missing
  rw [signedSingle_accepts] at run
  exact run

/-- One checked execution returns to the original caller with both
error words zero and no remaining stack items. The actual result
byte remains one after the pop. -/
theorem signedSingle_publicRV64 :
    let f := signedSingle
    scriptCheck .none signedCoins 2 f.tx = true ∧
      ∃ t, RVExecutePath f.tx 2 f.input f.hash f.signature f.key 0x83 true t ∧
        t.pc = 0x5000 ∧ t.regs 2 = old + 200 ∧ t.regs 27 = 0x6000 ∧
        t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.mem acceptedPtr = 1 ∧
        readLE t.mem (window 0 + 296) 8 = 0 ∧ (t.regs 10 == 0) = true := by
  obtain ⟨t, path, ⟨pc, top, thread, reply, depth, _, test⟩, held⟩ :=
    RVLegacyExecute.witness signedSingle_executeRV64 signedSingle_fields.1.1
  exact ⟨signedSingle_accepts, t, path, pc, top, thread, reply.1, reply.2, held rfl, depth, test⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
