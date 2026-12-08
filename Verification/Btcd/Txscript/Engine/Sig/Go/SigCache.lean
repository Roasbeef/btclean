import Txscript.Engine.State
import Txscript.Engine.Sig.Go.Struct
import Txscript.Crypto.HighS

/-!
  # The signature cache's method, in verdict form

  `checkSignature(sigCache, c)` (`sigvalidate.go`) calls the method
  `(*SigCache).checkSignature(c)` on a non-nil cache. The method is declared
  in `sigcache.go`, which the snapshot does not translate, so its behaviour
  is a contract. `SigCacheVerdictContract I` states it for a cache
  invariant `I`: given `I sc` and the checker's representation, the method
  returns the Lean verdict of the checker's key, signature and sighash,
  which is what `verifySigCheck`'s own triples return
  (`wpVerifySigCheckECDSA`, `wpVerifySigCheckSchnorr`).

  The form is a verdict, not a refinement of `verifySigCheck`'s weakest
  precondition: a hit returns `true` without running `verifySigCheck`, and
  from a weakest precondition of `verifySigCheck(c)` nothing gives the
  postcondition at `true` without executing it (finding 44).

  ## What the real method needs

  The method looks up the entry for the check's sighash and compares the
  entry's signature with `c.cacheSig` and its key with `c.pubKey`; on a hit
  it returns `true`, and on a miss it runs `verifySigCheck(c)` and adds the
  entry when that succeeds. For the real code `I sc` is the lock invariant
  of the cache's `sync.RWMutex` over its map: every entry `(h, cs, pk)` is
  an ECDSA success `Ecdsa.verifyEncoded false pk cs h` with a key that is
  not 32 bytes long, or a Schnorr success `Schnorr.verify pk h (cs.take 64)`
  with a 32-byte key. A hit is right only if the cached triple determines
  the check's verdict, so each triple of the contract takes what makes it
  so, each of which the engine meets:

  * ECDSA (kind `0`): `cacheSig` is the signature slice itself, and the key
    is not 32 bytes long. Both ECDSA call sites build the check with
    `cacheSig: sig` after `ECDSAPubKeyParses(pubKey)` returned true, and a
    key that parses is 33 or 65 bytes long. Without the length condition a
    Schnorr entry for a 32-byte key would answer an ECDSA check of the same
    bytes with `true`.
  * Schnorr (kind `1`): the signature is the first 64 bytes of `cacheSig`,
    the full witness signature, and the key is 32 bytes long. Both Schnorr
    call sites build the check with `cacheSig: t.fullSigBytes` after
    parsing an x-only key.

  `ownSigCache sc` is what a caller passing `sc` to `NewEngine` provides:
  `sc` is `nil`, or some invariant `I` meets the contract and holds of
  `sc`. A `nil` cache needs no invariant.

  The contract stays assumed: `sigcache.go` is not translated.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.btcsuite.btcd github_com.btcsuite.btcd.txscript.v2.internal
open TxscriptCrypto (toU8 ofU8)
open _root_.BtcLean.Btcd.ScriptCrypto (halfOrderBytes groupOrderBytes)

namespace TxscriptEngine
namespace Sig

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]
variable [txscript.v2.sigCheck.TypeAssumptions] [txscript.v2.sigCheckKind.TypeAssumptions]

/-- **The signature cache's method in verdict form** (module header), for
the cache invariant `I`. On a non-nil cache `sc` holding `I sc`, the method
`sc.checkSignature(c)` returns the Lean ECDSA verdict
`Ecdsa.verifyEncoded false` of an ECDSA check (kind `0`) of a 32-byte hash
whose `cacheSig` is its signature slice and whose key is not 32 bytes long,
and the Lean `Schnorr.verify` of a Schnorr check (kind `1`) of a 32-byte
hash whose key is 32 bytes long and whose signature is the first 64 bytes
of its `cacheSig`; it leaves the check unchanged. -/
def SigCacheVerdictContract (I : Loc → IProp GF) : Prop :=
  (∀ (sc c : Loc) (chk : txscript.v2.sigCheck) (pk sig hash : List w8),
    sc ≠ null → chk.kind' = W8 0 → chk.cacheSig' = chk.sig' → hash.length = 32 →
    pk.length ≠ 32 →
    {{ (scriptPkgs ∗ I sc ∗ c ↦ chk ∗ chk.pubKey' ↦*□ pk ∗ chk.sig' ↦*□ sig ∗
        chk.sigHash' ↦*□ hash ∗
        globalAddr scriptcrypto.groupOrder ↦□
          (array.mk 32 (ofU8 groupOrderBytes) : GoArray w8 32) ∗
        globalAddr scriptcrypto.halfOrder ↦□
          (array.mk 32 (ofU8 halfOrderBytes) : GoArray w8 32) : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType txscript.v2.SigCache.ty) go!"checkSignature"
          #sc)) (Val #c))
    {{ RET #(_root_.BtcLean.Secp256k1.Ecdsa.verifyEncoded false (toU8 pk) (toU8 sig)
        (toU8 hash)); c ↦ chk }}) ∧
  (∀ (sc c : Loc) (chk : txscript.v2.sigCheck) (pk sig cacheSig hash : List w8),
    sc ≠ null → chk.kind' = W8 1 → hash.length = 32 → pk.length = 32 →
    sig = cacheSig.take 64 →
    {{ (scriptPkgs ∗ I sc ∗ c ↦ chk ∗ chk.pubKey' ↦*□ pk ∗ chk.sig' ↦*□ sig ∗
        chk.cacheSig' ↦*□ cacheSig ∗ chk.sigHash' ↦*□ hash : IProp GF) }}
      (App (Val #(methods (go.GoType.PointerType txscript.v2.SigCache.ty) go!"checkSignature"
          #sc)) (Val #c))
    {{ RET #(_root_.BtcLean.Secp256k1.Schnorr.verify (toU8 pk) (toU8 hash) (toU8 sig));
        c ↦ chk }})

/-- The signature cache a caller passes to `NewEngine` (module header): `sc`
is `nil`, or some cache invariant meets `SigCacheVerdictContract` and holds
of `sc`. -/
def ownSigCache (sc : Loc) : IProp GF :=
  iprop(⌜sc = null⌝ ∨ ∃ I : Loc → IProp GF, ⌜SigCacheVerdictContract I⌝ ∗ □ I sc)

/-- `ownSigCache` is persistent. -/
instance instPersistentOwnSigCache (sc : Loc) : Persistent (ownSigCache (GF := GF) sc) := by
  unfold ownSigCache; infer_instance

end
end Sig
end TxscriptEngine
end Perennial
