import BtcLean.Impl.ISA.X86.BareVerify
import BtcLean.Impl.ISA.X86.ScriptHashAgree

/-!
  # Every legacy spend on Bitcoin Core for x86-64

  A legacy spend has no witness program in the locking script and none in the
  redeem script, or the witness flag is off. The run of VerifyScript from its
  entry to its return is compared with `scriptCheck`.

  Checked claims:
  * RAX is one exactly if `scriptCheck` accepts, and the status word is the
    code of the reference error.
  * This holds for every unlocking script, every locking script and every
    redeem script, with any opcodes, and with the P2SH and witness flags on
    or off.
  * The one exception is a script that reads an invalid number. The machine
    throws an exception there, and the theorem does not follow it.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (inputSpend)
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (scriptCheck verifyScript)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table cache image : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k : Nat}
  {u : State} {post : State → Prop} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}

/-- The input is a legacy spend that the theorem covers. -/
structure LegacySpend (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop where
  /-- Bitcoin Core allows the witness flag only together with the P2SH flag. -/
  needs : flags.witness = true → flags.p2sh = true
  /-- The locking script is not a witness program. -/
  plain : flags.witness = true →
    Script.witnessProgram? coin.output.scriptPubKey.code.val = none
  /-- The redeem script of a P2SH spend is not a witness program. -/
  inner : flags.witness = true →
    Script.isPayToScriptHash coin.output.scriptPubKey.code.val = true →
    ∀ code rest, Script.verifyLegacyStacks flags
        ((inputSpend coins i tx).signatureChecker none none) input.scriptSig.code.val
        coin.output.scriptPubKey.code.val = .ok (code :: rest) →
      Script.witnessProgram? code = none
  /-- No script reads an invalid number. -/
  numbers : verifyScript flags (inputSpend coins i tx) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i) ≠ .error (.script .invalidNumber)

/-- Bitcoin Core on x86-64 agrees with the Script rule for every legacy
spend. -/
theorem agree_legacy (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H S base R table image cache (inputSpend coins i tx) flags)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base fs R mine (k + legacyRequests R.sigCode R.lockCode) u)
    (legacy : LegacySpend flags coins i tx input coin)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (if scriptCheck flags coins i tx then 1 else 0)
        (spendStatus (verifyScript flags (inputSpend coins i tx) R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨needs, plain, inner, numbers⟩ := legacy
  rw [← at_.value] at next
  rw [← at_.lock] at plain inner numbers
  rw [← at_.sig] at inner numbers
  rw [← at_.items] at numbers
  exact verifyLegacy services fixed spend needs entry plain inner numbers next

end BtcLean.Impl.ISA.X86.ScriptHash
