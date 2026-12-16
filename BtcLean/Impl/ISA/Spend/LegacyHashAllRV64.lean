import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicRV64
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # The RV64 btcd public results on two ordinary ALL signatures

  Checked claims:
  * The signed input returns a nil error and depth zero, retaining the accepted byte.
  * Changing the second scalar by one returns the mapped error ten and depth zero.
  * Both public returns have witnesses among all permitted private stack choices.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script KeyHashFixture BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- Each weighted fixture with these parsed fields has both the universal
ordinary execution and a public return for its actual Script decision. -/
theorem AllFields.publicRV64 {f : Fixture} (fields : AllFields f) :
    RVOrdinaryPublic f.tx 2 f.input f.hash f.signature f.key 1
      (scriptCheck .none allCoins 2 f.tx) := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, key, signature, _, last, _, _⟩ := fields
  exact rvOrdinaryPublic_of_weight weight member ordered f.selected spent f.seq f.pk
    f.size f.same ⟨key, signature⟩ last (fun falseBranch => (by decide :
      ¬Sighash.isSingle ((1 : UInt8).toUInt32)) falseBranch.1)

/-- The valid signature yields the accepted bit for every admitted response. -/
theorem signedAll_executeRV64 :
    let f := signedAll
    RVOrdinaryExecute f.tx 2 f.input f.hash f.signature f.key 1 true := by
  have run := signedAll_fields.publicRV64
  rw [signedAll_accepts] at run
  exact run.1

/-- One checked execution returns to the original caller with both
error words zero and no remaining stack items. The actual result
byte remains one after the pop. -/
theorem signedAll_publicRV64 :
    let f := signedAll
    scriptCheck .none allCoins 2 f.tx = true ∧
      ∃ t, RVOrdinaryPath f.tx 2 f.input f.hash f.signature f.key 1 true t ∧
        t.pc = 0x5000 ∧ t.regs 2 = old + 200 ∧ t.regs 27 = 0x6000 ∧
        t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.mem acceptedPtr = 1 ∧
        readLE t.mem (window 0 + 296) 8 = 0 ∧ (t.regs 10 == 0) = true := by
  obtain ⟨t, path, ⟨pc, top, thread, reply, depth, _, test⟩, _, held⟩ :=
    RVOrdinaryExecute.witness signedAll_executeRV64 signedAll_fields.2.2.2.1
  exact ⟨signedAll_accepts, t, path, pc, top, thread, reply.1, reply.2, held rfl, depth, test⟩

/-- The changed scalar yields the rejected bit for every admitted response. -/
theorem invalidAll_executeRV64 :
    let f := invalidAll
    RVOrdinaryExecute f.tx 2 f.input f.hash f.signature f.key 1 false := by
  have run := invalidAll_fields.publicRV64
  rw [invalidAll_rejects] at run
  exact run.1

/-- One checked execution returns to the original caller with a
non-nil interface, error ten and no remaining stack items. -/
theorem invalidAll_publicRV64 :
    let f := invalidAll
    scriptCheck .none allCoins 2 f.tx = false ∧
      ∃ t, RVOrdinaryPath f.tx 2 f.input f.hash f.signature f.key 1 false t ∧
        t.pc = 0x5000 ∧ t.regs 2 = old + 200 ∧ t.regs 27 = 0x6000 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 ≠ 0 ∧
        Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
        ErrorAt t.mem (t.regs 11) 10 0x5ae763 44 ∧
        readLE t.mem (window 0 + 296) 8 = 0 ∧ (t.regs 10 == 0) = false := by
  obtain ⟨t, path, ⟨pc, top, thread, reply, depth, _, test⟩, _, _⟩ :=
    RVOrdinaryExecute.witness invalidAll_executeRV64 invalidAll_fields.2.2.2.1
  exact ⟨invalidAll_rejects, t, path, pc, top, thread, reply.1, reply.2.1, reply.2.2.1,
    reply.2.2.2, depth, test⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
