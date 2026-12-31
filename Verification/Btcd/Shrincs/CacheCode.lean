import Shrincs.KeyMaterial
import ShrincsGoose.CacheProof

/-!
  # Go types for the optional SHRINCS node cache

  The cache proofs need the generated types of the map keys, balanced
  subtrees and in-flight precomputations as well as both constructors.
-/

namespace Perennial.ShrincsGo
open github_com.btcsuite.btcd.shrincs

/-- Definitions of the Go structures and functions used by the optional cache. -/
structure CacheCode [GooseExts] [GoGlobalContext] [GoLocalContext]
    [GoSemanticsFunctions] : Prop where
  /-- The fixed and balanced maps use the translated coordinates. -/
  nodePos_type : nodePos.TypeAssumptions
  /-- The cache contains the generated mutex, root and maps. -/
  nodeCache_type : nodeCache.TypeAssumptions
  /-- The balanced subtrees have the translated layout. -/
  balancedCache_type : balancedCache.TypeAssumptions
  /-- A subtree build owns a completion channel. -/
  subtreeBuild_type : subtreeBuild.TypeAssumptions
  /-- The option enables the cache through the generated closure. -/
  WithNodeCache_unfold : FuncUnfold WithNodeCache [] WithNodeCache.impl
  /-- The node-cache constructor executes its body. -/
  newNodeCache_unfold : FuncUnfold newNodeCache [] newNodeCache.impl
  /-- The balanced-cache constructor executes its body. -/
  newBalancedCache_unfold : FuncUnfold newBalancedCache [] newBalancedCache.impl

end Perennial.ShrincsGo
