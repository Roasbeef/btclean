import BtcLean.Impl.ISA.Spend.KeyHashLegacyPublicX86
import BtcLean.Impl.ISA.Spend.LegacyHashInvalidPair

/-!
  # A parsed but invalid input on x86-64 btcd

  Checked claims:
  * The key matches and both DER fields parse.
  * Failure of the ECDSA equation gives an empty item and an
    error-ten return at depth zero.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script KeyHashFixture BtcLean.Impl.Btcd.RiscV
open RV64.EngineWitness (old window)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

/-- The failed equation reaches the error return for every admitted
private stack choice after both parser checks succeed. -/
theorem invalidSingle_executeX86 :
    let f := invalidSingle
    XLegacyExecute f.tx 2 f.input f.hash f.signature f.key 0x83 false := by
  obtain ⟨passed, last, single, missing, _⟩ := invalidSingle_fields
  have spent : invalidCoins[2]? = some invalidSingle.coin := rfl
  have run := xLegacyExecute invalidSingle.limits rfl invalidSingle.selected spent
    invalidSingle.seq invalidSingle.pk invalidSingle.size invalidSingle.same passed
    last single missing
  rw [invalidSingle_rejects] at run
  exact run

/-- Choosing zero private scratch gives a checked public return to
the saved caller with the measured error-ten interface and depth zero. -/
theorem invalidSingle_publicX86 :
    let f := invalidSingle
    scriptCheck .none invalidCoins 2 f.tx = false ∧
      ∃ t, XExecutePath f.tx 2 f.input f.hash f.signature f.key 0x83 false t ∧
        t.pc = 0x5000 ∧ t.regs 4 = old + 208 ∧ t.regs 5 = 0x7318 ∧
        t.regs 14 = 0x6000 ∧ t.fsBase = 0 ∧ t.regs 0 = btcdAMD64ErrorITabBase ∧
        t.regs 3 ≠ 0 ∧ Text.Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
        ErrorAt t.mem (t.regs 3) 10 0xad607b 44 ∧
        readLE t.mem (window 0 + 296) 8 = 0 ∧ (t.regs 0 == 0) = false := by
  obtain ⟨t, path, ret, test, _⟩ :=
    XLegacyExecute.witness invalidSingle_executeX86 invalidSingle_fields.1.1
  change X86.Execute.Rejected _ _ _ _ _ _ _ _ _ _ at ret
  obtain ⟨pc, sp, bp, g, fs, _, _, tag, value, table, data, depth, _, _⟩ := ret
  exact ⟨invalidSingle_rejects, t, path, pc, sp, bp, g, fs, tag, value, table, data,
    depth, test⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
