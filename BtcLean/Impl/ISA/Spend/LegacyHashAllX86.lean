import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryPublicX86
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict

/-!
  # The two ordinary x86-64 P2PKH public results

  Checked claims:
  * Both method-one spends reach CHECKSIG under all admitted scratch choices.
  * The signed transaction returns a nil interface and the second returns error ten.
  * Both returns restore the caller with an empty stack.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script KeyHashFixture BtcLean.Impl.Btcd.RiscV
open RV64.EngineWitness (old window)
open BtcLean.Impl.ISA.TokenizerImages X86.EngineWitness.KeyHash

set_option maxRecDepth 65536

/-- A parsed method-one fixture uses the regular signing path
and reaches the public decision for any prior scratch choices. -/
theorem AllFields.executeX86 {f : Fixture} {ok : Bool} (fields : AllFields f)
    (decision : scriptCheck .none allCoins 2 f.tx = ok) :
    XOrdinaryExecute f.tx 2 f.input f.hash f.signature f.key 1 ok := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, pub, der, _, last, _⟩ := fields
  have run := xOrdinaryExecute_of_weight weight member ordered f.selected spent f.seq
    f.pk f.size f.same ⟨pub, der⟩ last
    (fun h => (by decide : ¬Sighash.isSingle (1 : UInt8).toUInt32) h.1)
  rw [decision] at run
  exact run

/-- The signed third input succeeds at the public caller under
each prior scratch choice. -/
theorem signedAll_executeX86 :
    let f := signedAll
    XOrdinaryExecute f.tx 2 f.input f.hash f.signature f.key 1 true :=
  signedAll_fields.executeX86 signedAll_accepts

/-- The second parsed signature fails its equation and reaches
the public error return under each prior scratch choice. -/
theorem invalidAll_executeX86 :
    let f := invalidAll
    XOrdinaryExecute f.tx 2 f.input f.hash f.signature f.key 1 false :=
  invalidAll_fields.executeX86 invalidAll_rejects

/-- The signed example restores the actual caller and returns nil
with a retained true byte and depth zero. -/
theorem signedAll_publicX86 :
    let f := signedAll
    scriptCheck .none allCoins 2 f.tx = true ∧
      ∃ t, XOrdinaryPath f.tx 2 f.input f.hash f.signature f.key 1 true t ∧
        t.pc = 0x5000 ∧ t.regs 4 = old + 208 ∧ t.regs 5 = 0x7318 ∧
        t.regs 14 = 0x6000 ∧ t.fsBase = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
        t.mem acceptedPtr = 1 ∧
        readLE t.mem (window 0 + 296) 8 = 0 ∧ (t.regs 0 == 0) = true := by
  obtain ⟨t, path, ret, test, one⟩ :=
    XOrdinaryExecute.witness signedAll_executeX86 signedAll_fields.2.2.2.1
  change X86.Execute.Accepted _ _ _ _ _ _ _ _ _ _ at ret
  obtain ⟨pc, sp, bp, g, fs, _, _, tag, value, depth, _, _⟩ := ret
  exact ⟨signedAll_accepts, t, path, pc, sp, bp, g, fs, tag, value, one rfl, depth, test⟩

/-- The second example restores the caller and returns a mapped
error-ten interface at depth zero after both parsers succeeded. -/
theorem invalidAll_publicX86 :
    let f := invalidAll
    scriptCheck .none allCoins 2 f.tx = false ∧
      ∃ t, XOrdinaryPath f.tx 2 f.input f.hash f.signature f.key 1 false t ∧
        t.pc = 0x5000 ∧ t.regs 4 = old + 208 ∧ t.regs 5 = 0x7318 ∧
        t.regs 14 = 0x6000 ∧ t.fsBase = 0 ∧ t.regs 0 = btcdAMD64ErrorITabBase ∧
        t.regs 3 ≠ 0 ∧ Text.Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
        ErrorAt t.mem (t.regs 3) 10 0xad607b 44 ∧
        readLE t.mem (window 0 + 296) 8 = 0 ∧ (t.regs 0 == 0) = false := by
  obtain ⟨t, path, ret, test, _⟩ :=
    XOrdinaryExecute.witness invalidAll_executeX86 invalidAll_fields.2.2.2.1
  change X86.Execute.Rejected _ _ _ _ _ _ _ _ _ _ at ret
  obtain ⟨pc, sp, bp, g, fs, _, _, tag, value, table, data, depth, _, _⟩ := ret
  exact ⟨invalidAll_rejects, t, path, pc, sp, bp, g, fs, tag, value, table, data,
    depth, test⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
