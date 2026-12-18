import SailExecuteKeyParseReceiver

/-!
  # Sail fetches in the linked verifier and parsers

  Each call site uses its own restricted image up to the linked
  callee. These same intervals also cover the return paths.

  Checked claims:
  * The three verifier and parser images agree with Sail at all
      supported halfword starts.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)

set_option maxRecDepth 65536

/-- The verifier constructor supplies the only instruction bytes. -/
abbrev newVerifierText : Permissions :=
  withinText ram btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size

/-- The verifier constructor has a matching Sail decode
at every supported, halfword-aligned instruction. -/
theorem newVerifierFetches :
    everyHalfword btcdRV64NewBaseSigVerifier 0
      (btcdRV64NewBaseSigVerifier.size / 2) = true := by
  decide +kernel

/-- The verifier parser supplies the only instruction bytes. -/
abbrev parseVerifierText : Permissions :=
  withinText ram btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size

/-- The verifier parser has a matching Sail decode
at every supported, halfword-aligned instruction. -/
theorem parseVerifierFetches :
    everyHalfword btcdRV64ParseBaseSigVerifier 0
      (btcdRV64ParseBaseSigVerifier.size / 2) = true := by
  decide +kernel

/-- The key and signature parser supplies the only instruction bytes. -/
abbrev parseValuesText : Permissions :=
  withinText ram btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size

/-- The key and signature parser has a matching Sail decode
at every supported, halfword-aligned instruction. -/
theorem parseValuesFetches :
    everyHalfword btcdRV64ParseBaseSigAndPubkey 0
      (btcdRV64ParseBaseSigAndPubkey.size / 2) = true := by
  decide +kernel

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.newVerifierFetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.parseVerifierFetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.parseValuesFetches

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
