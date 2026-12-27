import BtcLean.Impl.ISA.X86.CacheLinked
import BtcLean.Impl.ISA.X86.EverySpendVerify

/-!
  # Bitcoin Core on x86-64 with the code of its signature cache

  Block validation checks signatures with CachingTransactionSignatureChecker.
  Here the lookup in the signature cache and the storing of a new entry are the
  linked functions of Bitcoin Core. The proof assumes nothing about the entries
  that a lookup finds.

  VerifyScript runs with permissions that include no byte of the table. The
  premises about it speak about the memory with fixed bytes in the place of the
  table. The premise `clear` is about SHA-256: no signature that this run checks
  has the digest of a different signature in the log or in this run, or the zero
  digest.

  Checked claims:
  * `agree_every_linked`: VerifyScript returns the judgment of `scriptCheck` for
    every spend. At the end each entry of the table still comes from a valid
    signature. This holds for a checker that stores new entries and for one that
    does not.

  Limits: one thread runs. The lock functions and the other functions of the C
  library are contracts. The table has fewer than 2^31 entries.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (RunsZero)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SignatureCache inputCheck scriptCheck verifyScriptBy cachedCheck_none)
open BtcLean.Script.SignatureCache (Confused)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open CacheTables (Installed Serves)

variable {q p : Permissions} {H : Heap (Data q)} {outer low : Library} {S : Word × Nat}
  {base blank : Memory} {fs table tx cache image src : Word} {R : VerifyCall}
  {rows : List StackRow} {mine : List (Word × Nat)} {k i : Nat} {s : State}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {input : TxIn} {coins : List Coin} {tx' : Tx} {coin : Coin} {T : CacheTable}
  {I : CacheImports} {store : SignatureCache} {log : List (List UInt8)}

/-- With the code of the signature cache VerifyScript returns the judgment of the consensus
rule. The library `outer` has the functions that VerifyScript calls outside of the proof. The
library `low` has the same functions on the whole memory and the ones that the cache calls. -/
theorem agree_every_linked
    (throws : Throws q H (withVerifiers q H T.place store outer) S base)
    (services : Services q H (withVerifiers q H T.place store outer) S base encode pair)
    (fixed : VerifyFixed q H (withVerifiers q H T.place store outer) S base
      (hidden T.regions blank s).mem fs R) (code : Witness.Linked q base)
    (spend : VerifySpend q H (withVerifiers q H T.place store outer) S base R table image cache
      (inputCheck none coins i tx') flags)
    (witness : Witness.WitnessSpend q H (withVerifiers q H T.place store outer) S base R table
      image cache src rows (inputCheck none coins i tx') (RunsZero flags
        (inputCheck none coins i tx') R.sigCode R.lockCode))
    (needs : flags.witness = true → flags.p2sh = true)
    (at_ : VerifyInput R coins i tx' input coin)
    (entry : VerifyEntry q H S base fs R mine
      (k + everyRequests flags R.sigCode R.lockCode R.items) (hidden T.regions blank s))
    (tap : ∀ program, flags.witness = true ∧ flags.taproot = true → program.length = 32 →
      Script.witnessProgram? coin.output.scriptPubKey.code.val = some (1, program) →
      tx'.inputWitness i ≠ [] →
        ∃ P input out, CoreTaproot.Supplies q H (withVerifiers q H T.place store outer) S base
          encode R.checker P (inputCheck none coins i tx') input out)
    (srv : Serves low p T) (behind : Behind q T.regions blank outer low) (other : Other outer)
    (heap : outer.Covers (heapLibrary H)) (secp : outer.Covers (secpLibrary q encode pair))
    (keys : outer.Covers (XOnly.library q encode)) (installed : Installed q p T I s.mem)
    (honest : T.Sound (store.Stores (· ∈ log)) s.mem)
    (clear : ∀ t input, Visits (CheckedStep p) low s t → asked store t = some input →
      ¬Confused (Reached p low store log s) input) :
    Served p low (fun v => (∃ status,
      VerifyDone q H S base (hidden T.regions blank s).mem fs R mine k
        (if scriptCheck flags coins i tx' then 1 else 0) status (hidden T.regions blank v)) ∧
      Installed q p T I v.mem ∧ T.Sound (store.Stores (Reached p low store log s)) v.mem) s :=
  Served.cached (post := fun v => ∃ status, VerifyDone q H S base (hidden T.regions blank s).mem
      fs R mine k (if scriptCheck flags coins i tx' then 1 else 0) status v)
    (agree_every throws services fixed code spend witness needs at_ entry tap fun _ done =>
      .done ⟨_, cachedCheck_none (flags := flags) (coins := coins) (i := i) (tx := tx') ▸ done⟩)
    srv behind other heap secp keys services.faithful installed honest clear

end BtcLean.Impl.ISA.X86.ScriptHash
