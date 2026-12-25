import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.Btcd.RiscV.Execution

/-!
  # The secp256k1 functions called by RV64 Core

  CPubKey::Verify and the lax DER parser call four functions of
  libsecp256k1. Their code is linked into the binary at fixed addresses.

  Checked claims:
  * The entries have distinct addresses, so the program counter selects
    one function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- The four secp256k1 functions of one signature check. -/
inductive SecpService where
  /-- secp256k1_ec_pubkey_parse. -/
  | key
  /-- secp256k1_ecdsa_signature_parse_compact. -/
  | compact
  /-- secp256k1_ecdsa_signature_normalize. -/
  | normalize
  /-- secp256k1_ecdsa_verify. -/
  | verify
  deriving DecidableEq

/-- The linked entry of each function. -/
def SecpService.base : SecpService → Word
  | .key => coreRV64SecpPubKeyParseBase
  | .compact => coreRV64SecpParseCompactBase
  | .normalize => coreRV64SecpSignatureNormalizeBase
  | .verify => coreRV64SecpVerifyBase

/-- The linked bytes of each function. -/
def SecpService.image : SecpService → Array (BitVec 8)
  | .key => coreRV64SecpPubKeyParse
  | .compact => coreRV64SecpParseCompact
  | .normalize => coreRV64SecpSignatureNormalize
  | .verify => coreRV64SecpVerify

/-- The entry address identifies the function. -/
theorem SecpService.base_inj {a b : SecpService} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

end BtcLean.Impl.ISA.RV64.CoreSpend
