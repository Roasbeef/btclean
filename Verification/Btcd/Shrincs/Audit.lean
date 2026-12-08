import Shrincs.Address
import Shrincs.Base2b
import Shrincs.WotsIndexes
import Shrincs.Hasher
import Shrincs.WotsCMap
import Shrincs.WotsChain
import Shrincs.WotsPubKey
import Shrincs.Hypertree
import Shrincs.Fxmss
import Shrincs.Fors
import Shrincs.MessageHash
import Shrincs.Sha256Marshal
import Shrincs.NewHasher
import Shrincs.VerifyParts
import Shrincs.VerifyStateless
import Shrincs.VerifyStateful
import Shrincs.Verify
import Shrincs.SemanticsConsistent
import Lean

/-!
  # Axiom audit for the SHRINCS Go proofs

  Checks the transitive axiom dependencies of the SHRINCS triples and their
  pure lemmas against the repository's allowlist: `propext`,
  `Classical.choice`, `Quot.sound`. The code assumptions are the fields of
  `ShrincsCode` and appear as a hypothesis in each theorem's type, never as
  an axiom.
-/

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Perennial.ShrincsGo.array_window,
      ``Perennial.ShrincsGo.be8,
      ``Perennial.ShrincsGo.be16,
      ``Perennial.ShrincsGo.be32,
      ``Perennial.ShrincsGo.be64,
      ``Perennial.ShrincsGo.beToU16_2,
      ``Perennial.ShrincsGo.beToU64_8,
      ``Perennial.ShrincsGo.bigEndian_global,
      ``Perennial.ShrincsGo.wpPutUint16,
      ``Perennial.ShrincsGo.wpPutUint32,
      ``Perennial.ShrincsGo.wpPutUint64,
      ``Perennial.ShrincsGo.wpUint16,
      ``Perennial.ShrincsGo.wpUint64,
      ``Perennial.ShrincsGo.wpPutUint16At,
      ``Perennial.ShrincsGo.wpPutUint32At,
      ``Perennial.ShrincsGo.wpPutUint64At,
      ``Perennial.ShrincsGo.word1_unbalanced,
      ``Perennial.ShrincsGo.word1_balanced,
      ``Perennial.ShrincsGo.wpNewAddress,
      ``Perennial.ShrincsGo.wpWotsTWHashAddr,
      ``Perennial.ShrincsGo.wpWotsTWPRFAddr,
      ``Perennial.ShrincsGo.wpWotsTWPKAddr,
      ``Perennial.ShrincsGo.wpXmssTreeAddr,
      ``Perennial.ShrincsGo.wpForsTreeAddr,
      ``Perennial.ShrincsGo.wpForsRootsAddr,
      ``Perennial.ShrincsGo.wpForsPRFAddr,
      ``Perennial.ShrincsGo.wpWotsCHashAddr,
      ``Perennial.ShrincsGo.wpWotsCPRFAddr,
      ``Perennial.ShrincsGo.wpWotsCPKAddr,
      ``Perennial.ShrincsGo.wpWotsCGrindAddr,
      ``Perennial.ShrincsGo.wpFxmssTreeAddr,
      ``Perennial.ShrincsGo.base2bLoop_succ,
      ``Perennial.ShrincsGo.refill_step,
      ``Perennial.ShrincsGo.shl8_or_toNat,
      ``Perennial.ShrincsGo.digit_eq,
      ``Perennial.ShrincsGo.mask_toNat,
      ``Perennial.ShrincsGo.set_prefix,
      ``Perennial.ShrincsGo.wpBase2b,
      ``Perennial.ShrincsGo.sum_take_le,
      ``Perennial.ShrincsGo.checksum_step,
      ``Perennial.ShrincsGo.tail_set,
      ``Perennial.ShrincsGo.tail_get,
      ``Perennial.ShrincsGo.digit4,
      ``Perennial.ShrincsGo.wpWotsTWIndexes,
      ``Perennial.ShrincsGo.wpSumIntoArray,
      ``Perennial.ShrincsGo.wpFinish,
      ``Perennial.ShrincsGo.wpTweak,
      ``Perennial.ShrincsGo.tweak_bytes,
      ``Perennial.ShrincsGo.wpF,
      ``Perennial.ShrincsGo.wpPrf,
      ``Perennial.ShrincsGo.wpCopyArrayInto,
      ``Perennial.ShrincsGo.wpH2,
      ``Perennial.ShrincsGo.wpTweakRep,
      ``Perennial.ShrincsGo.wpFRep,
      ``Perennial.ShrincsGo.wpPrfRep,
      ``Perennial.ShrincsGo.wpH2Rep,
      ``Perennial.ShrincsGo.wpCopyPrefixInto,
      ``Perennial.ShrincsGo.wpClearWindow,
      ``Perennial.ShrincsGo.wpPutUint16Tail,
      ``Perennial.ShrincsGo.wpHGrind,
      ``Perennial.ShrincsGo.wpHGrindRep,
      ``Perennial.ShrincsGo.wotsCMapDigest_eq,
      ``Perennial.ShrincsGo.wpWotsCMapDigest,
      ``Perennial.ShrincsGo.chainSteps_succ,
      ``Perennial.ShrincsGo.wpWotsTWChain,
      ``Perennial.ShrincsGo.wpWotsCChain,
      ``Perennial.ShrincsGo.sint_W64_nat,
      ``Perennial.ShrincsGo.sint_nat_W64_nat,
      ``Perennial.ShrincsGo.uint_mul16,
      ``Perennial.ShrincsGo.uint_succ_mul16,
      ``Perennial.ShrincsGo.uint_two_add_mul16,
      ``Perennial.ShrincsGo.uint_two_add_succ_mul16,
      ``Perennial.ShrincsGo.subslice_ofU8,
      ``Perennial.ShrincsGo.tips_step,
      ``Perennial.ShrincsGo.wotsTwMessageToIndexes_length,
      ``Perennial.ShrincsGo.be16_toNat,
      ``Perennial.ShrincsGo.wotsC_counter,
      ``Perennial.ShrincsGo.wotsCPubkeyFromSig_eq,
      ``Perennial.ShrincsGo.wpWotsTWCompress,
      ``Perennial.ShrincsGo.wpWotsCCompress,
      ``Perennial.ShrincsGo.wpWotsTWPubKeyFromSig,
      ``Perennial.ShrincsGo.wpWotsCPubKeyFromSig,
      ``Perennial.ShrincsGo.merkleAuthRoot_succ,
      ``Perennial.ShrincsGo.merkleAuthRoot_length,
      ``Perennial.ShrincsGo.bit_u32,
      ``Perennial.ShrincsGo.wpXmssRootFromSig,
      ``Perennial.ShrincsGo.wpHypertreeRoot,
      ``Perennial.ShrincsGo.shiftRight_u64,
      ``Perennial.ShrincsGo.bit0_u64,
      ``Perennial.ShrincsGo.wpFxmssRootFromSig,
      ``Perennial.ShrincsGo.slice_slice_spec,
      ``Perennial.ShrincsGo.forsPubkeyFromSig_eq,
      ``Perennial.ShrincsGo.wpForsPubKeyFromSig,
      ``Perennial.ShrincsGo.wpWriteArray,
      ``Perennial.ShrincsGo.wpWriteAll,
      ``Perennial.ShrincsGo.wpHMsgSL,
      ``Perennial.ShrincsGo.wpLeafPosition,
      ``Perennial.ShrincsGo.wpHMsgSF,
      ``Perennial.ShrincsGo.wpCopyWindow,
      ``Perennial.ShrincsGo.wpDigestMessage,
      ``Perennial.ShrincsGo.hMsgSLContract_of,
      ``Perennial.ShrincsGo.hMsgSFContract_of,
      ``Perennial.ShrincsGo.digestMessageContract_of,
      ``Perennial.ShrincsGo.beToU32_4,
      ``Perennial.ShrincsGo.be32_roundtrip,
      ``Perennial.ShrincsGo.be64_roundtrip,
      ``Perennial.ShrincsGo.absorbed_restored,
      ``Perennial.ShrincsGo.wpBEUint32,
      ``Perennial.ShrincsGo.wpBEUint64,
      ``Perennial.ShrincsGo.wpConsumeUint32,
      ``Perennial.ShrincsGo.wpConsumeUint64,
      ``Perennial.ShrincsGo.wpBEAppendUint32,
      ``Perennial.ShrincsGo.wpBEAppendUint64,
      ``Perennial.ShrincsGo.wpAppendBinary,
      ``Perennial.ShrincsGo.wpMarshalBinary,
      ``Perennial.ShrincsGo.wpUnmarshalBinary,
      ``Perennial.ShrincsGo.unmarshalContract_of,
      ``Perennial.ShrincsGo.wpNewHasher,
      ``Perennial.ShrincsGo.sdiv_add7_8,
      ``Perennial.ShrincsGo.boundMessage_eq,
      ``Perennial.ShrincsGo.node_eq_decide,
      ``Perennial.ShrincsGo.wpContextPrefix,
      ``Perennial.ShrincsGo.wpLeafIndexSize,
      ``Perennial.ShrincsGo.slhDsaVerify_eq,
      ``Perennial.ShrincsGo.publicKey_fields,
      ``Perennial.ShrincsGo.wpVerifyStateless,
      ``Perennial.ShrincsGo.fromBytesBE_zeros_append,
      ``Perennial.ShrincsGo.fromBytesBE_lt,
      ``Perennial.ShrincsGo.shrincsVerifyStateful_eq,
      ``Perennial.ShrincsGo.wpVerifyStateful,
      ``Perennial.ShrincsGo.shrincsVerify_publicKeyOf,
      ``Perennial.ShrincsGo.wpVerify,
      ``Perennial.ShrincsGo.wpVerify_of,
      ``Perennial.ShrincsGo.SemanticsModel.extend_step_of_notCovered,
      ``Perennial.ShrincsGo.SemanticsModel.addedStep_det,
      ``Perennial.ShrincsGo.SemanticsModel.isGoStepPureDet_of_addedStep,
      ``Perennial.ShrincsGo.SemanticsModel.intoVal_w64_ne_w32,
      ``Perennial.ShrincsGo.SemanticsModel.semanticsExtend,
      ``Perennial.ShrincsGo.SemanticsModel.sliceU32Semantics_extend,
      ``Perennial.ShrincsGo.SemanticsModel.arrayEqSemantics_extend,
      ``Perennial.ShrincsGo.SemanticsModel.sliceToNodeContract_of_step,
      ``Perennial.ShrincsGo.SemanticsModel.sliceToNodeContract_extend,
      ``Perennial.ShrincsGo.SemanticsModel.shrincsCode_extend,
      ``Perennial.ShrincsGo.SemanticsModel.sha256Code_extend,
      ``Perennial.ShrincsGo.SemanticsModel.genericSha256Executed_extend,
      ``Perennial.ShrincsGo.SemanticsModel.sha256MarshalCode_extend,
      ``Perennial.ShrincsGo.SemanticsModel.semanticsHypotheses_consistent] do
    let axioms ← liftCoreM (collectAxioms name)
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
