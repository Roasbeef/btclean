import BtcLean.Crypto.Shrincs.Params
/-!
  # SHRINCS addresses

  The reference's `Address` class and its twelve subclasses, as one
  inductive type with a constructor per subclass. Every constructor starts
  with the common prefix `height` (one byte) and `index` (eight bytes), then
  carries the subclass's payload fields in the reference's order.
  `Address.toBytes` is the reference's `to_bytes`, built from `pack`: the
  prefix, the address-type byte, and three 32-bit payload words, 22 bytes in
  all, big-endian.

  The reference's field annotations (`UInt8`, `UInt32`, `UInt64`) state
  ranges, not storage, so the fields here are `Nat`; `Address.InRange` states
  the ranges.
-/

namespace BtcLean.Shrincs

/-- A typed address for the tweakable hash functions. On the stateless path
`height` and `index` name a hypertree layer and an XMSS tree; on the stateful
path they name an FXMSS node. -/
inductive Address where
  /-- `WotsTwHash`: one step of a WOTS-TW chain. -/
  | wotsTwHash (height index keypairIndex chainIndex hashIndex : Nat)
  /-- `WotsTwPrf`: the secret start of a WOTS-TW chain. -/
  | wotsTwPrf (height index keypairIndex chainIndex : Nat)
  /-- `WotsTwPk`: the compression of a WOTS-TW public key. -/
  | wotsTwPk (height index keypairIndex : Nat)
  /-- `XmssTree`: a node of a hypertree XMSS tree. -/
  | xmssTree (height index treeHeight treeIndex : Nat)
  /-- `ForsTree`: a node or leaf of a FORS tree. -/
  | forsTree (height index keypairIndex treeHeight treeIndex : Nat)
  /-- `ForsRoots`: the compression of the FORS roots. -/
  | forsRoots (height index keypairIndex : Nat)
  /-- `ForsPrf`: the secret preimage of a FORS leaf. -/
  | forsPrf (height index keypairIndex treeIndex : Nat)
  /-- `WotsCHash`: one step of a WOTS+C chain. -/
  | wotsCHash (height index chainIndex hashIndex : Nat)
  /-- `WotsCPrf`: the secret start of a WOTS+C chain, bound to the tree shape
  and depth. -/
  | wotsCPrf (height index : Nat) (treeBalanced : Bool) (treeDepth chainIndex : Nat)
  /-- `WotsCPk`: the compression of a WOTS+C public key. -/
  | wotsCPk (height index : Nat)
  /-- `WotsCGrind`: the WOTS+C grinding hash. -/
  | wotsCGrind (height index : Nat)
  /-- `FxmssTree`: a node of the FXMSS tree. -/
  | fxmssTree (height index : Nat)
  deriving DecidableEq, Repr

namespace Address

/-- `Address.pack` of the reference: the one-byte height, eight-byte index,
one-byte address type, and three four-byte payload words, big-endian. -/
def pack (height index addressType : Nat) (word1 word2 word3 : Nat := 0) : List UInt8 :=
  toBytesBE 1 height ++ toBytesBE 8 index ++ toBytesBE 1 addressType
    ++ toBytesBE 4 word1 ++ toBytesBE 4 word2 ++ toBytesBE 4 word3

/-- `to_bytes` of each address subclass in the reference: `pack` with the
subclass's address type and its payload fields in their words. -/
def toBytes : Address → List UInt8
  | wotsTwHash h i keypair chain hash => pack h i slWotsTwHash keypair chain hash
  | wotsTwPrf h i keypair chain => pack h i slWotsTwPrf keypair chain
  | wotsTwPk h i keypair => pack h i slWotsTwPk keypair
  | xmssTree h i treeHeight treeIndex => pack h i slXmssTree 0 treeHeight treeIndex
  | forsTree h i keypair treeHeight treeIndex => pack h i slForsTree keypair treeHeight treeIndex
  | forsRoots h i keypair => pack h i slForsRoots keypair
  | forsPrf h i keypair treeIndex => pack h i slForsPrf keypair 0 treeIndex
  | wotsCHash h i chain hash => pack h i sfWotsCHash 0 chain hash
  | wotsCPrf h i balanced depth chain =>
    pack h i sfWotsCPrf ((if balanced then 1 else 0) * 2 ^ 24 + depth * 2 ^ 16) chain
  | wotsCPk h i => pack h i sfWotsCPk
  | wotsCGrind h i => pack h i sfWotsCGrind
  | fxmssTree h i => pack h i sfFxmssTree

end Address

end BtcLean.Shrincs
