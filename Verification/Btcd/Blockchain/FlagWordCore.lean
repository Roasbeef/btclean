import Blockchain.FlagWord
import BtcLean.Consensus.Activation.ScriptFlags

/-!
  # btcd's block flag word against Core's block flags

  btcd's `checkConnectBlock` checks a block's scripts under
  `blockScriptFlags(enforceBIP0016, enforceDERSig, enforceCLTV, enforceCSV,
  enforceSegWit, taprootActive)`, whose value is `blockFlagWord` of the six
  booleans (`wpBlockScriptFlags`). The rule `BlockConnects` checks them under
  `ScriptFlagParams.blockScriptFlags height hash`, Core's
  `GetBlockScriptFlags`. This module states exactly when the two agree, as
  the consensus flags `flagsOf` reads from btcd's word.

  The two are computed differently. Core starts every block outside the
  exception list from P2SH, WITNESS and TAPROOT and adds DERSIG,
  CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY and NULLDUMMY by buried
  deployment height. btcd has no exception list and sets each flag from its
  own activation test: BIP16 by the block timestamp
  (`>= 1333238400`), DERSIG and CHECKLOCKTIMEVERIFY by the header version and
  `BIP0066Height`/`BIP0065Height`, CHECKSEQUENCEVERIFY, WITNESS with
  NULLDUMMY, and TAPROOT by the version-bits state of the parent. So outside
  the exceptions btcd's word reads as Core's flags exactly when BIP16, segwit
  and Taproot are enforced, the three height tests agree with Core's
  heights, and the height is at or above Core's segwit height
  (`flagsOf_blockFlagWord_eq_heightFlags_iff`). With Taproot not enforced
  they differ at every height (`flagsOf_blockFlagWord_ne_heightFlags_of_taproot`):
  on mainnet btcd's Taproot deployment has `MinActivationHeight` 709,632, so
  every block below that height outside the two exceptions is checked by
  btcd under fewer flags than the rule names.

  At the two mainnet exception blocks the words agree for the activation
  tests the real blocks have. Block 170,060 (the BIP16 exception) is below
  363,725 and Core checks it under no flag; btcd's word is empty when the
  block's timestamp is before `1333238400`, which it is, since the block was
  accepted under the timestamp-activated BIP16 rule it violates
  (`mainnet_flagsOf_blockFlagWord_bip16Exception`). Block 692,261 (the
  Taproot exception) is checked by Core under every flag but TAPROOT, and
  btcd's Taproot deployment is not active there
  (`mainnet_flagsOf_blockFlagWord_taprootException`). With its built-in
  checkpoints enabled, which is the default, btcd does not run scripts at
  all at or below its last checkpoint (810,000 on mainnet, `runScripts`),
  which covers both blocks. `--nocheckpoints` or an empty
  `Config.Checkpoints` removes that gate: btcd then runs scripts below
  709,632 without TAPROOT and below 481,824 without WITNESS, fewer flags
  than the rule's, so the historical chain is still accepted.

  Checked claims:
  * `flagsOf_blockFlagWord_eq_addBuried_iff`: btcd's word reads as Core's
    flags from a starting set field by field.
  * `flagsOf_blockFlagWord_eq_blockScriptFlags_iff`: the same for Core's
    flags of a block, with the starting set the block's exception entry or
    the default.
  * `flagsOf_blockFlagWord_eq_heightFlags_iff`: the statement above for a
    block outside the exceptions.
  * `flagsOf_blockFlagWord_ne_heightFlags_of_taproot`,
    `flagsOf_blockFlagWord_ne_heightFlags_of_segwit`: without Taproot or
    without segwit enforced, btcd's word is not Core's flags outside the
    exceptions, at any height.
  * `mainnet_flagsOf_blockFlagWord_of_segwit_le`: on mainnet, from 481,824,
    outside the exceptions, the word with all six tests true reads as the
    block's flags.
  * `mainnet_flagsOf_blockFlagWord_bip16Exception`,
    `mainnet_flagsOf_blockFlagWord_taprootException`: the two exception
    blocks above.
-/

namespace Perennial
namespace BlockchainCheck

open _root_.BtcLean.Script (Flags)
open _root_.BtcLean.Consensus (ScriptFlagParams)
open TxscriptEngine

/-- btcd's block flag word reads as Core's flags built from the starting set
`base` at `height` exactly when each of the seven flags agrees: P2SH,
WITNESS and TAPROOT are `base`'s, and DERSIG, CHECKLOCKTIMEVERIFY,
CHECKSEQUENCEVERIFY and NULLDUMMY (which btcd sets with WITNESS) are
`base`'s or on from the deployment height. -/
theorem flagsOf_blockFlagWord_eq_addBuried_iff (p : ScriptFlagParams) (height : Nat)
    (base : Flags) (bip16 derSig cltv csv segwit taproot : Bool) :
    flagsOf (blockFlagWord bip16 derSig cltv csv segwit taproot) = p.addBuried height base ↔
      bip16 = base.p2sh ∧ derSig = (base.derSig || decide (p.derSigHeight ≤ height)) ∧
        segwit = (base.nullDummy || decide (p.segwitHeight ≤ height)) ∧
        cltv = (base.checkLockTimeVerify || decide (p.checkLockTimeVerifyHeight ≤ height)) ∧
        csv = (base.checkSequenceVerify || decide (p.checkSequenceVerifyHeight ≤ height)) ∧
        segwit = base.witness ∧ taproot = base.taproot := by
  rw [flagsOf_blockFlagWord]
  simp only [ScriptFlagParams.addBuried, Flags.mk.injEq]

/-- btcd's block flag word reads as Core's flags for the block at `height`
with hash `hash` exactly when the seven flags agree field by field with the
block's exception entry, or the default set when it has none, with the
deployment flags added. -/
theorem flagsOf_blockFlagWord_eq_blockScriptFlags_iff (p : ScriptFlagParams) (height : Nat)
    (hash : _root_.BtcLean.Hash256) (bip16 derSig cltv csv segwit taproot : Bool) :
    flagsOf (blockFlagWord bip16 derSig cltv csv segwit taproot) =
        p.blockScriptFlags height hash ↔
      let base := (p.exceptions.lookup hash).getD ScriptFlagParams.defaultFlags
      bip16 = base.p2sh ∧ derSig = (base.derSig || decide (p.derSigHeight ≤ height)) ∧
        segwit = (base.nullDummy || decide (p.segwitHeight ≤ height)) ∧
        cltv = (base.checkLockTimeVerify || decide (p.checkLockTimeVerifyHeight ≤ height)) ∧
        csv = (base.checkSequenceVerify || decide (p.checkSequenceVerifyHeight ≤ height)) ∧
        segwit = base.witness ∧ taproot = base.taproot :=
  flagsOf_blockFlagWord_eq_addBuried_iff p height _ ..

/-- Outside the exceptions, btcd's block flag word reads as Core's flags at
`height` exactly when BIP16, segwit and Taproot are enforced, the DERSIG,
CHECKLOCKTIMEVERIFY and CHECKSEQUENCEVERIFY tests are true exactly from
Core's heights, and `height` is at or above Core's segwit height. -/
theorem flagsOf_blockFlagWord_eq_heightFlags_iff (p : ScriptFlagParams) (height : Nat)
    (bip16 derSig cltv csv segwit taproot : Bool) :
    flagsOf (blockFlagWord bip16 derSig cltv csv segwit taproot) = p.heightFlags height ↔
      bip16 = true ∧ segwit = true ∧ taproot = true ∧
        derSig = decide (p.derSigHeight ≤ height) ∧
        cltv = decide (p.checkLockTimeVerifyHeight ≤ height) ∧
        csv = decide (p.checkSequenceVerifyHeight ≤ height) ∧ p.segwitHeight ≤ height := by
  rw [ScriptFlagParams.heightFlags, flagsOf_blockFlagWord_eq_addBuried_iff]
  simp only [ScriptFlagParams.defaultFlags, Flags.none, Bool.false_or]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    subst h1 h6 h7
    exact ⟨rfl, rfl, rfl, h2, h4, h5, of_decide_eq_true h3.symm⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    subst h1 h2 h3
    exact ⟨rfl, h4, (decide_eq_true h7).symm, h5, h6, rfl, rfl⟩

/-- Outside the exceptions, btcd's block flag word without Taproot enforced
is not Core's flags at any height: Core's have TAPROOT on. -/
theorem flagsOf_blockFlagWord_ne_heightFlags_of_taproot (p : ScriptFlagParams) (height : Nat)
    (bip16 derSig cltv csv segwit : Bool) :
    flagsOf (blockFlagWord bip16 derSig cltv csv segwit false) ≠ p.heightFlags height := by
  rw [Ne, flagsOf_blockFlagWord_eq_heightFlags_iff]
  simp

/-- Outside the exceptions, btcd's block flag word without segwit enforced
is not Core's flags at any height: Core's have WITNESS on. -/
theorem flagsOf_blockFlagWord_ne_heightFlags_of_segwit (p : ScriptFlagParams) (height : Nat)
    (bip16 derSig cltv csv taproot : Bool) :
    flagsOf (blockFlagWord bip16 derSig cltv csv false taproot) ≠ p.heightFlags height := by
  rw [Ne, flagsOf_blockFlagWord_eq_heightFlags_iff]
  simp

/-- On mainnet, for a block at height 481,824 or later whose hash is neither
exception hash, btcd's block flag word with all six activation tests true
reads as the block's flags. -/
theorem mainnet_flagsOf_blockFlagWord_of_segwit_le {height : Nat}
    {hash : _root_.BtcLean.Hash256} (h : 481824 ≤ height)
    (h₁ : hash ≠ ScriptFlagParams.bip16ExceptionHash)
    (h₂ : hash ≠ ScriptFlagParams.taprootExceptionHash) :
    flagsOf (blockFlagWord true true true true true true) =
      ScriptFlagParams.mainnet.blockScriptFlags height hash := by
  rw [ScriptFlagParams.mainnet_blockScriptFlags_of_ne height h₁ h₂,
    ScriptFlagParams.mainnet_heightFlags_of_segwit_le h]
  rfl

/-- On mainnet, below height 363,725, btcd's block flag word reads as the
flags of the BIP16 exception block exactly when all six activation tests are
false. -/
theorem mainnet_flagsOf_blockFlagWord_bip16Exception {height : Nat} (h : height < 363725)
    (bip16 derSig cltv csv segwit taproot : Bool) :
    flagsOf (blockFlagWord bip16 derSig cltv csv segwit taproot) =
        ScriptFlagParams.mainnet.blockScriptFlags height ScriptFlagParams.bip16ExceptionHash ↔
      bip16 = false ∧ derSig = false ∧ cltv = false ∧ csv = false ∧ segwit = false ∧
        taproot = false := by
  rw [ScriptFlagParams.mainnet_blockScriptFlags_bip16Exception h, flagsOf_blockFlagWord]
  simp only [Flags.none, Flags.mk.injEq]
  tauto

/-- On mainnet, from height 481,824, btcd's block flag word reads as the
flags of the Taproot exception block exactly when the BIP16, DERSIG,
CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY and segwit tests are true and the
Taproot test is false. -/
theorem mainnet_flagsOf_blockFlagWord_taprootException {height : Nat} (h : 481824 ≤ height)
    (bip16 derSig cltv csv segwit taproot : Bool) :
    flagsOf (blockFlagWord bip16 derSig cltv csv segwit taproot) =
        ScriptFlagParams.mainnet.blockScriptFlags height
          ScriptFlagParams.taprootExceptionHash ↔
      bip16 = true ∧ derSig = true ∧ cltv = true ∧ csv = true ∧ segwit = true ∧
        taproot = false := by
  rw [ScriptFlagParams.mainnet_blockScriptFlags_taprootException h, flagsOf_blockFlagWord]
  simp only [Flags.all, Flags.mk.injEq]
  tauto

end BlockchainCheck
end Perennial
