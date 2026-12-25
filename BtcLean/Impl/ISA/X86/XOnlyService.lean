import BtcLean.Impl.Btcd.RiscV.Execution
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.MemmoveImage

/-!
  # The functions called by x86-64 XOnlyPubKey

  The methods of XOnlyPubKey call three functions of libsecp256k1. The
  constructor copies its 32 bytes with memmove.

  Checked claims:
  * The entries have distinct addresses, so the program counter selects
    one function.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

/-- The four functions. -/
inductive Service where
  /-- secp256k1_xonly_pubkey_parse. -/
  | parse
  /-- secp256k1_schnorrsig_verify. -/
  | verify
  /-- secp256k1_xonly_pubkey_tweak_add_check. -/
  | tweak
  /-- memmove through its PLT stub. -/
  | move
  deriving DecidableEq

/-- The linked entry of each function. -/
def Service.base : Service → Word
  | .parse => coreAMD64SecpXOnlyParseBase
  | .verify => coreAMD64SecpSchnorrVerifyBase
  | .tweak => coreAMD64SecpXOnlyTweakCheckBase
  | .move => coreAMD64MemmovePLTBase

/-- The linked bytes at each entry. For memmove these are the stub that
jumps to the loaded function. -/
def Service.code : Service → Array (BitVec 8)
  | .parse => coreAMD64SecpXOnlyParse
  | .verify => coreAMD64SecpSchnorrVerify
  | .tweak => coreAMD64SecpXOnlyTweakCheck
  | .move => coreAMD64MemmovePLT

/-- The entry address identifies the function. -/
theorem Service.base_inj {a b : Service} (h : a.base = b.base) : a = b := by
  revert h
  cases a <;> cases b <;> decide

end BtcLean.Impl.ISA.X86.XOnly
