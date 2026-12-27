import BtcLean.Impl.ISA.X86.EarlySpendVerify
import BtcLean.Impl.ISA.X86.ScriptHashAgree

/-!
  # Every spend before Taproot on Bitcoin Core for x86-64

  The run of VerifyScript from its entry to its return is compared with
  `scriptCheck`. The spends are bare, P2SH, P2WPKH, P2WSH, P2WPKH inside P2SH
  and P2WSH inside P2SH, and spends with a witness program of another version
  or size. Left out is only a native version 1 program of 32 bytes under the
  TAPROOT flag.

  Checked claims:
  * `accept_beforeTaproot`: Bitcoin Core accepts every such spend that the
    reference accepts. Nothing is assumed about the scripts or the witness.
  * `agree_beforeTaproot_every`: RAX is one exactly if `scriptCheck` accepts,
    and the status word is the code of the reference error. The theorem uses
    the assumption about the C++ exception runtime, because Core reports a
    number that is too long with an exception.
  * `agree_beforeTaproot`: the same without this assumption for spends that do
    not stop at a number that is too long.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (EarlySpend RunsZero TaprootLock verifyScript_valid)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (cachedCheck inputCheck verifyScriptBy)
open BtcLean.Secp256k1 (Point)

variable {seen : Option Script.SignatureCache} {p : Permissions} {H : Heap (Data p)} {lib : Library}
  {S : Word × Nat} {base : Memory}
  {fs table cache image src : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}

/-- Bitcoin Core on x86-64 agrees with the Script rule for every spend that
does not follow the Taproot rules, also if a number is too long. -/
theorem agree_beforeTaproot_every (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : Witness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) (RunsZero flags (inputCheck seen coins i tx) R.sigCode
        R.lockCode))
    (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base fs R mine
      (k + earlyRequests R.sigCode R.lockCode R.items) u)
    (early : flags.witness = true → ¬TaprootLock flags coin.output.scriptPubKey.code.val)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  rw [← at_.value] at next
  rw [← at_.lock] at early
  exact verifyEarly services fixed code spend witness needs entry early
    (fun _ => throws) next

/-- Bitcoin Core on x86-64 agrees with the Script rule for every spend that
does not follow the Taproot rules, if no number is too long. -/
theorem agree_beforeTaproot (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : Witness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) (RunsZero flags (inputCheck seen coins i tx) R.sigCode
        R.lockCode))
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base fs R mine
      (k + earlyRequests R.sigCode R.lockCode R.items) u)
    (covered : EarlySpend seen flags coins i tx input coin)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (if cachedCheck seen flags coins i tx then 1 else 0)
        (spendStatus (verifyScriptBy flags (inputCheck seen coins i tx) R.sigCode R.lockCode
          R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨needs, early, numbers⟩ := covered
  rw [← at_.value] at next
  rw [← at_.lock] at early
  rw [← at_.sig, ← at_.lock, ← at_.items] at numbers
  exact verifyEarly services fixed code spend witness needs entry early
    (fun bad => absurd bad numbers) next

/-- Bitcoin Core on x86-64 accepts every valid spend that does not follow the
Taproot rules. -/
theorem accept_beforeTaproot (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx) flags)
    (witness : Witness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx) (RunsZero flags (inputCheck seen coins i tx) R.sigCode
        R.lockCode))
    (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx input coin)
    (entry : VerifyEntry p H S base fs R mine
      (k + earlyRequests R.sigCode R.lockCode R.items) u)
    (early : flags.witness = true → ¬TaprootLock flags coin.output.scriptPubKey.code.val)
    (valid : cachedCheck seen flags coins i tx = true)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have fine := verifyScript_valid at_.ordered at_.selected at_.spent valid
  refine agree_beforeTaproot services fixed code spend witness at_ entry
    (.valid needs early fine) fun v done => next v ?_
  rwa [at_.sig, at_.lock, at_.items, fine, valid, ite_eq_left rfl] at done

end BtcLean.Impl.ISA.X86.ScriptHash
