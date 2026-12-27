import BtcLean.Impl.ISA.X86.EverySpendVerify

/-!
  # Bitcoin Core on x86-64 with a signature cache keeps the consensus rule

  Block validation checks signatures with CachingTransactionSignatureChecker. It skips the
  verification of a signature that its cache holds. `agree_every` gives the verdict for the
  entries that the cache really holds. Here the verdict is the one of the consensus rule.

  Checked claims:
  * `agree_every_fair`: VerifyScript returns the judgment of `scriptCheck` for every spend if
    no query of the spend finds an entry for an invalid signature.
  * `agree_every_honest`: this holds for a cache whose entries come from the valid signatures
    in a log, unless a query of the spend has the digest of another input in the log or the
    zero digest.
  * `accept_every_honest`: with such a cache it accepts every valid spend.

  Limits: the lookup SignatureCache::Get is a contract here. `CacheGet.library` states which
  entries it finds. `EverySpendLinked` runs its code and also covers a checker that stores new
  entries.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (RunsZero)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (CheckContext SpendContext cachedCheck cachedCheck_fair cachedCheck_honest
  inputCheck scriptCheck scriptCheckQueries)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize

variable {seen : Option Script.SignatureCache} {p : Permissions} {H : Heap (Data p)} {lib : Library}
  {S : Word × Nat} {base : Memory}
  {fs table tx cache image src : Word} {R : VerifyCall} {rows : List StackRow}
  {mine : List (Word × Nat)} {k i : Nat} {u : State} {post : State → Prop}
  {ctx : CheckContext} {flags : Script.Flags} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {program : List UInt8} {zero : Prop}
  {input : TxIn} {coins : List Coin} {tx' : Tx} {coin : Coin}

/-- With any cache that answers no query of the spend wrongly, VerifyScript returns the judgment
of the consensus rule. -/
theorem agree_every_fair (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx') flags)
    (witness : Witness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx') (RunsZero flags (inputCheck seen coins i tx') R.sigCode
        R.lockCode))
    (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx' input coin)
    (entry : VerifyEntry p H S base fs R mine
      (k + everyRequests flags R.sigCode R.lockCode R.items) u)
    (tap : ∀ program, flags.witness = true ∧ flags.taproot = true → program.length = 32 →
      Script.witnessProgram? coin.output.scriptPubKey.code.val = some (1, program) →
      tx'.inputWitness i ≠ [] →
        ∃ P input out, CoreTaproot.Supplies p H lib S base encode R.checker P
          (inputCheck seen coins i tx') input out)
    (fair : ∀ q ∈ scriptCheckQueries flags
        (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx'⟩) coins i tx',
      ¬(inputCheck seen coins i tx').FalseHit q)
    (next : ∀ v status, VerifyDone p H S base u.mem fs R mine k
        (if scriptCheck flags coins i tx' then 1 else 0) status v → Served p lib post v) :
    Served p lib post u :=
  agree_every throws services fixed code spend witness needs at_ entry tap fun v done =>
    next v _ (cachedCheck_fair fair ▸ done)

/-- With a cache whose entries come from the valid signatures in a log, VerifyScript returns the
judgment of the consensus rule, unless a query of the spend is mistaken for one in the log. -/
theorem agree_every_honest (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx') flags)
    (witness : Witness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx') (RunsZero flags (inputCheck seen coins i tx') R.sigCode
        R.lockCode))
    (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx' input coin)
    (entry : VerifyEntry p H S base fs R mine
      (k + everyRequests flags R.sigCode R.lockCode R.items) u)
    (tap : ∀ program, flags.witness = true ∧ flags.taproot = true → program.length = 32 →
      Script.witnessProgram? coin.output.scriptPubKey.code.val = some (1, program) →
      tx'.inputWitness i ≠ [] →
        ∃ P input out, CoreTaproot.Supplies p H lib S base encode R.checker P
          (inputCheck seen coins i tx') input out)
    {log : List (List UInt8)} (honest : ∀ c ∈ seen, c.Honest log)
    (apart : ∀ q ∈ scriptCheckQueries flags
        (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx'⟩) coins i tx',
      ¬(inputCheck seen coins i tx').Mistaken log q)
    (next : ∀ v status, VerifyDone p H S base u.mem fs R mine k
        (if scriptCheck flags coins i tx' then 1 else 0) status v → Served p lib post v) :
    Served p lib post u :=
  agree_every throws services fixed code spend witness needs at_ entry tap fun v done =>
    next v _ ((cachedCheck_honest honest).resolve_right (by simpa using apart) ▸ done)

/-- With such a cache VerifyScript accepts every valid spend. -/
theorem accept_every_honest (throws : Throws p H lib S base)
    (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R) (code : Witness.Linked p base)
    (spend : VerifySpend p H lib S base R table image cache (inputCheck seen coins i tx') flags)
    (witness : Witness.WitnessSpend p H lib S base R table image cache src rows
      (inputCheck seen coins i tx') (RunsZero flags (inputCheck seen coins i tx') R.sigCode
        R.lockCode))
    (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx' input coin)
    (entry : VerifyEntry p H S base fs R mine
      (k + everyRequests flags R.sigCode R.lockCode R.items) u)
    (tap : ∀ program, flags.witness = true ∧ flags.taproot = true → program.length = 32 →
      Script.witnessProgram? coin.output.scriptPubKey.code.val = some (1, program) →
      tx'.inputWitness i ≠ [] →
        ∃ P input out, CoreTaproot.Supplies p H lib S base encode R.checker P
          (inputCheck seen coins i tx') input out)
    {log : List (List UInt8)} (honest : ∀ c ∈ seen, c.Honest log)
    (apart : ∀ q ∈ scriptCheckQueries flags
        (SpendContext.spendChecker ⟨coins.map Coin.output, i, tx'⟩) coins i tx',
      ¬(inputCheck seen coins i tx').Mistaken log q)
    (valid : scriptCheck flags coins i tx' = true)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u :=
  accept_every throws services fixed code spend witness needs at_ entry tap
    (((cachedCheck_honest honest).resolve_right (by simpa using apart)).trans valid) next

end BtcLean.Impl.ISA.X86.ScriptHash
