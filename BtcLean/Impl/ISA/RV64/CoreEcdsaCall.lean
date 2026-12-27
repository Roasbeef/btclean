import BtcLean.Impl.ISA.Core.CacheOperands
import BtcLean.Impl.ISA.RV64.CoreCheckerBase

/-!
  # A call of the caching ECDSA verifier on RV64

  The checker calls the verifier of its class with the key, the digest and the
  signature. The caller does not see the entries of the signature cache.

  Checked claims:
  * The registers and the memory at the call give the three operands.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Ecdsa.verifyEncoded)
open Core (CacheSeat keyBytes vectorBytes keyBytes_eq vectorBytes_eq)
open ShaReply (argument)

/-- The state `t` is a call by the checker with its frame at `sp`. -/
structure EcdsaCall (p : Permissions) (H : Heap (Data p)) (place : Word) (cache : SignatureCache)
    (S : Word × Nat) (base : Memory) (cell sp checker a : Word) (mine : List (Word × Nat)) (k : Nat)
    (key digest body : List UInt8) (t : State) : Prop where
  /-- The program. -/
  ses : ∃ lib, Session p H lib S base cell
  /-- The context of libsecp256k1. -/
  held : SecpHeld p H S base
  /-- The code is mapped. -/
  code : ∀ c : CacheCode, Mapped c.base c.code base ∧ TextAccess p c.base c.code.size
  /-- The operands in the frame of the checker. -/
  operands : VerifierOperands p H S base sp a mine k key digest body t.mem
  /-- The two fields that the class adds are not on the stack. -/
  object : Apart S (checker + 40#64, 16)
  /-- The conditions of the verifier. -/
  request : CacheVerifyEcdsa.Request p (cacheSp sp) cell t (.salts place) cache checker
    (sp + 8#64) a (sp + 64#64) (sp + 32#64) digest key body

/-- The verdict on the signature that this call names. -/
def ecdsaVerdict (t : State) : Bool :=
  Ecdsa.verifyEncoded false (keyBytes t.mem (t.regs 12)) (vectorBytes t.mem (t.regs 11))
    (argument t.mem (t.regs 13) 32#64)

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base : Memory}
  {cell sp checker a place : Word} {mine : List (Word × Nat)} {k : Nat}
  {key digest body : List UInt8} {t : State} {cache : SignatureCache}

/-- It is the verdict on the operands. -/
theorem EcdsaCall.verdict
    (c : EcdsaCall p H place cache S base cell sp checker a mine k key digest body t) :
    ecdsaVerdict t = Ecdsa.verifyEncoded false key body digest := by
  have r := c.request
  rw [ecdsaVerdict, r.keyArg, r.vecArg, r.hashArg, keyBytes_eq c.operands.shape r.keyBytes,
    vectorBytes_eq r.first r.last r.sigBytes, r.hashBytes]

end BtcLean.Impl.ISA.RV64.CoreSpend
