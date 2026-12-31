import Shrincs.StdBigEndian

/-!
  # The code assumptions of the SHRINCS proofs

  Goose's package-level `Assumptions` class for `shrincs` is dropped from the
  snapshot (`ShrincsGoose/Dropped.txt`), because it bundles
  `crypto/hmac`'s assumptions, which have no translation here. The proofs
  therefore take the facts they use as the fields of `ShrincsCode`: each
  `FuncUnfold` says a package function call runs Goose's translation of its
  Go body, and each `TypeAssumptions` field is the snapshot's own class for a
  type. A `TypeAssumptions` class states a type's underlying type and method
  sets and, for a struct, that reading or replacing each field is a single
  pure Goose step with the expected result. No field states what a SHRINCS
  function returns; the triples prove that. `bigEndian_nonnull` says the
  package variable `binary.BigEndian` has an address, from which
  `bigEndian_global` gives its points-to.
-/

namespace Perennial
namespace ShrincsGo
open github_com.btcsuite.btcd.shrincs

/-- **The code assumptions of the SHRINCS proofs**: the package functions the
proofs call are Goose's translations of their Go bodies, the package types
satisfy their snapshot `TypeAssumptions`, and `binary.BigEndian` has an
address. -/
structure ShrincsCode [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- The `address` type's facts. -/
  address_type : address.TypeAssumptions
  /-- The `node` type's facts. -/
  node_type : node.TypeAssumptions
  /-- `binary.bigEndian`'s facts and value-method bodies. -/
  bigEndian_type : encoding.binary.bigEndian.TypeAssumptions
  /-- The package variable `binary.BigEndian` has a non-null address. -/
  bigEndian_nonnull : globalAddr encoding.binary.BigEndian ≠ null
  /-- `newAddress` unfolds to its body. -/
  newAddress_unfold : FuncUnfold newAddress [] newAddress.impl
  /-- `wotsTWHashAddr` unfolds to its body. -/
  wotsTWHashAddr_unfold : FuncUnfold wotsTWHashAddr [] wotsTWHashAddr.impl
  /-- `wotsTWPRFAddr` unfolds to its body. -/
  wotsTWPRFAddr_unfold : FuncUnfold wotsTWPRFAddr [] wotsTWPRFAddr.impl
  /-- `wotsTWPKAddr` unfolds to its body. -/
  wotsTWPKAddr_unfold : FuncUnfold wotsTWPKAddr [] wotsTWPKAddr.impl
  /-- `xmssTreeAddr` unfolds to its body. -/
  xmssTreeAddr_unfold : FuncUnfold xmssTreeAddr [] xmssTreeAddr.impl
  /-- `forsTreeAddr` unfolds to its body. -/
  forsTreeAddr_unfold : FuncUnfold forsTreeAddr [] forsTreeAddr.impl
  /-- `forsRootsAddr` unfolds to its body. -/
  forsRootsAddr_unfold : FuncUnfold forsRootsAddr [] forsRootsAddr.impl
  /-- `forsPRFAddr` unfolds to its body. -/
  forsPRFAddr_unfold : FuncUnfold forsPRFAddr [] forsPRFAddr.impl
  /-- `wotsCHashAddr` unfolds to its body. -/
  wotsCHashAddr_unfold : FuncUnfold wotsCHashAddr [] wotsCHashAddr.impl
  /-- `wotsCPRFAddr` unfolds to its body. -/
  wotsCPRFAddr_unfold : FuncUnfold wotsCPRFAddr [] wotsCPRFAddr.impl
  /-- `wotsCPKAddr` unfolds to its body. -/
  wotsCPKAddr_unfold : FuncUnfold wotsCPKAddr [] wotsCPKAddr.impl
  /-- `wotsCGrindAddr` unfolds to its body. -/
  wotsCGrindAddr_unfold : FuncUnfold wotsCGrindAddr [] wotsCGrindAddr.impl
  /-- `fxmssTreeAddr` unfolds to its body. -/
  fxmssTreeAddr_unfold : FuncUnfold fxmssTreeAddr [] fxmssTreeAddr.impl
  /-- `base2b` unfolds to its body. -/
  base2b_unfold : FuncUnfold base2b [] base2b.impl
  /-- `wotsTWIndexes` unfolds to its body. -/
  wotsTWIndexes_unfold : FuncUnfold wotsTWIndexes [] wotsTWIndexes.impl
  /-- The `hasher` type's facts and method bodies. -/
  hasher_type : hasher.TypeAssumptions
  /-- The `lanes` type's facts and method bodies. -/
  lanes_type : lanes.TypeAssumptions
  /-- The `lane` type's facts, for the local struct of `chains`. -/
  lane_type : lane.TypeAssumptions
  /-- The `encoding.BinaryUnmarshaler` interface type's facts. -/
  binaryUnmarshaler_type : encoding.BinaryUnmarshaler.TypeAssumptions
  /-- The `encoding.BinaryMarshaler` interface type's facts. -/
  binaryMarshaler_type : encoding.BinaryMarshaler.TypeAssumptions
  /-- The `encoding.BinaryAppender` interface type's facts. -/
  binaryAppender_type : encoding.BinaryAppender.TypeAssumptions
  /-- `newHasher` unfolds to its body. -/
  newHasher_unfold : FuncUnfold newHasher [] newHasher.impl
  /-- `writeAll` unfolds to its body. -/
  writeAll_unfold : FuncUnfold writeAll [] writeAll.impl
  /-- `hMsgSL` unfolds to its body. -/
  hMsgSL_unfold : FuncUnfold hMsgSL [] hMsgSL.impl
  /-- `leafPosition` unfolds to its body. -/
  leafPosition_unfold : FuncUnfold leafPosition [] leafPosition.impl
  /-- `hMsgSF` unfolds to its body. -/
  hMsgSF_unfold : FuncUnfold hMsgSF [] hMsgSF.impl
  /-- `digestMessage` unfolds to its body. -/
  digestMessage_unfold : FuncUnfold digestMessage [] digestMessage.impl
  /-- The `PublicKey` type's facts. -/
  publicKey_type : PublicKey.TypeAssumptions
  /-- `contextPrefix` unfolds to its body. -/
  contextPrefix_unfold : FuncUnfold contextPrefix [] contextPrefix.impl
  /-- `leafIndexSize` unfolds to its body. -/
  leafIndexSize_unfold : FuncUnfold leafIndexSize [] leafIndexSize.impl
  /-- `verifyStateless` unfolds to its body. -/
  verifyStateless_unfold : FuncUnfold verifyStateless [] verifyStateless.impl
  /-- `verifyStateful` unfolds to its body. -/
  verifyStateful_unfold : FuncUnfold verifyStateful [] verifyStateful.impl
  /-- `Verify` unfolds to its body. -/
  Verify_unfold : FuncUnfold Verify [] Verify.impl
  /-- The `Shape` type's facts. -/
  shape_type : Shape.TypeAssumptions
  /-- The `Structure` type's facts and method bodies. -/
  structure_type : Structure.TypeAssumptions
  /-- The seed and layout used by the WOTS+C chains. -/
  leafSecret_type : leafSecret.TypeAssumptions
  /-- `fxmssSubtree` unfolds to its body. -/
  fxmssSubtree_unfold : FuncUnfold fxmssSubtree [] fxmssSubtree.impl
  /-- `unbalancedNodes` unfolds to its body. -/
  unbalancedNodes_unfold : FuncUnfold unbalancedNodes [] unbalancedNodes.impl
  /-- `slRoot` unfolds to its body. -/
  slRoot_unfold : FuncUnfold slRoot [] slRoot.impl
  /-- `sphxSign` unfolds to its body. -/
  sphxSign_unfold : FuncUnfold sphxSign [] sphxSign.impl
  /-- `parLeaves` unfolds to its body. -/
  parLeaves_unfold : FuncUnfold parLeaves [] parLeaves.impl
  /-- The `PrivateKey` type's facts and method bodies. -/
  privateKey_type : PrivateKey.TypeAssumptions
  /-- `GenerateKey` unfolds to its body. -/
  GenerateKey_unfold : FuncUnfold GenerateKey [] GenerateKey.impl
  /-- The `signOptions` type's facts. -/
  signOptions_type : signOptions.TypeAssumptions
  /-- The `SignOption` function type's facts. -/
  signOption_type : SignOption.TypeAssumptions
  /-- `WithStateCounter` unfolds to its body. -/
  WithStateCounter_unfold : FuncUnfold WithStateCounter [] WithStateCounter.impl
  /-- `WithAuxRand` unfolds to its body. -/
  WithAuxRand_unfold : FuncUnfold WithAuxRand [] WithAuxRand.impl
  /-- `ParsePublicKey` unfolds to its body. -/
  ParsePublicKey_unfold : FuncUnfold ParsePublicKey [] ParsePublicKey.impl
  /-- `ParsePrivateKey` unfolds to its body. -/
  ParsePrivateKey_unfold : FuncUnfold ParsePrivateKey [] ParsePrivateKey.impl

end ShrincsGo
end Perennial
