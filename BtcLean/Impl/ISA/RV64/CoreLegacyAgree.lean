import BtcLean.Impl.ISA.RV64.CoreBareVerify
import BtcLean.Impl.ISA.RV64.CoreScriptHashAgree
import BtcLean.Impl.ISA.Spend.LegacySpend

/-!
  # Every legacy spend on Bitcoin Core for RV64

  A legacy spend has no witness program in the locking script and none in the
  redeem script, or the witness flag is off. The run of VerifyScript from its
  entry to its return is compared with `scriptCheck`.

  Checked claims:
  * If every opcode has a proof, the return value is one exactly if
    `scriptCheck` accepts, and the status word is the code of the reference
    error.
  * This holds for every unlocking script, every locking script and every
    redeem script, with the P2SH and witness flags on or off.
  * The one exception is a script that reads an invalid number, because Core
    reports it with a C++ exception.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (LegacySpend inputSpend)
open BtcLean.Impl.ISA.X86.ScriptHash (spendStatus)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (scriptCheck verifyScript)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {table cache image : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k price : Nat}
  {u : State} {post : State → Prop} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}

/-- Bitcoin Core on RV64 agrees with the Script rule for every legacy
spend, if every opcode has a proof. -/
theorem agree_legacy (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H S base R table image cache (inputSpend coins i tx) flags)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base R mine (k + legacyRequests price R.sigCode R.lockCode) u)
    (proved : ∀ op, OpcodeRuns price op) (legacy : LegacySpend flags coins i tx input coin)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (if scriptCheck flags coins i tx then 1 else 0)
        (spendStatus (verifyScript flags (inputSpend coins i tx) R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨needs, plain, inner, numbers⟩ := legacy
  rw [← at_.value] at next
  rw [← at_.lock] at plain inner numbers
  rw [← at_.sig] at inner numbers
  rw [← at_.items] at numbers
  exact verifyLegacy services fixed spend needs proved entry plain inner numbers next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
