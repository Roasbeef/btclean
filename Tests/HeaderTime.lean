import BtcLean.Consensus.Header.Contextual
import BtcLean.Consensus.Header.LockTimeContext
import Tests.GoldenVectors
/-!
  # Header time and version rules

  Finite checks of the median time past, the two timestamp rules, the
  version rule and their composition (`BtcLean/Consensus/Header/`). These
  are tests, not proofs: each `#guard` evaluates one case at build time.

  Hand-built chains cover fewer than eleven headers, exactly eleven, more
  than eleven, even counts, unsorted timestamps, and a header time equal to
  the median, which is rejected.

  Mainnet headers 156,103 to 156,124 are inlined as raw wire hex, read from
  mempool.space. They are checked to decode, to be hash-linked, and to end at
  the block hash the explorer gave for 156,124; their heights are not
  authenticated. Each of the eleven newest has at least eleven predecessors
  in the run, so its full window is present: each passes `time-too-old`, and
  the median time past does not decrease from one to the next, while block
  156,114's timestamp is earlier than block 156,113's.

  The six headers at the version boundaries (227,930 and 227,931; 363,724
  and 363,725; 388,380 and 388,381) are also from mempool.space. Each of the
  three activation headers hashes to the block hash Core v28.0's
  `CMainParams` names for that height (`BIP34Hash`, and the comments on
  `BIP65Height` and `BIP66Height`, `src/kernel/chainparams.cpp:92-95`), and
  each preceding header hashes to the activation header's `prevBlockHash`,
  so these six headers and their heights are authenticated against Core's
  source.
-/

namespace Tests.HeaderTime

open BtcLean BtcLean.Consensus BtcLean.Serialize Tests.GoldenVectors

set_option linter.hashCommand false

/-! ## Hand-built headers -/

/-- A header with the given time and version and every other field zero. -/
def header (time : UInt32) (version : UInt32 := 1) : BlockHeader :=
  ⟨version, 0, 0, time, 0, 0⟩

/-- Headers with the given times, in the given (tip-first) order. -/
def headers (times : List UInt32) : List BlockHeader :=
  times.map fun time => header time

/-- Eleven unsorted timestamps, a permutation of 1 to 11; the median is 6. -/
def eleven : List UInt32 := [11, 3, 7, 1, 9, 5, 2, 10, 4, 8, 6]

/-! ### The median -/

#guard median [] == 0
#guard medianTimePast [] == 0
#guard medianTimePast (headers [5]) == 5
-- Fewer than eleven, odd count, unsorted: sorted `[1, 2, 3]`, index 1.
#guard medianTimePast (headers [3, 1, 2]) == 2
-- Even count: sorted `[1, 2, 3, 4]`, index `4 / 2 = 2`, the upper middle element.
#guard medianTimePast (headers [4, 1, 3, 2]) == 3
#guard medianTimePast (headers [10, 20]) == 20
-- Exactly eleven, unsorted.
#guard medianTimePast (headers eleven) == 6
-- More than eleven: the twelfth header and deeper are not read.
#guard medianTimePast (headers (eleven ++ [1000])) == 6
#guard medianTimePast (headers (eleven ++ [0, 0, 0, 0, 0])) == 6
-- The input order does not matter.
#guard medianTimePast (headers eleven.reverse) == 6
-- Repeated values.
#guard medianTimePast (headers [7, 7, 7, 1, 1]) == 7

/-! ### `time-too-old` -/

/-- A context at height 100 with the given predecessors and header time. -/
def context (previous : List BlockHeader) (time : UInt32) : HeaderContext :=
  ⟨100, previous, header time⟩

#guard HeaderContext.timeAfterMedianRule.check (context (headers eleven) 7)
-- A time equal to the median is rejected.
#guard !HeaderContext.timeAfterMedianRule.check (context (headers eleven) 6)
#guard !HeaderContext.timeAfterMedianRule.check (context (headers eleven) 5)
-- A time below the parent's own time is still accepted when above the median.
#guard HeaderContext.timeAfterMedianRule.check (context (headers eleven) 8)
-- Fewer than eleven predecessors.
#guard HeaderContext.timeAfterMedianRule.check (context (headers [3, 1, 2]) 3)
#guard !HeaderContext.timeAfterMedianRule.check (context (headers [3, 1, 2]) 2)
-- An even count compares against the upper middle element.
#guard !HeaderContext.timeAfterMedianRule.check (context (headers [4, 1, 3, 2]) 3)
#guard HeaderContext.timeAfterMedianRule.check (context (headers [4, 1, 3, 2]) 4)
-- No predecessors: the median is `0`; Core never evaluates this case.
#guard HeaderContext.timeAfterMedianRule.check (context [] 1)
#guard !HeaderContext.timeAfterMedianRule.check (context [] 0)

-- A chain whose timestamps go down at its tip and still satisfies the rule.
#guard decide (TimestampsAfterMedian (headers [5, 6, 4, 3, 2, 1]))
#guard !decide (TimestampsAfterMedian (headers [3, 6, 4, 3, 2, 1]))

/-! ### `time-too-new` -/

#guard futureTimeRule.check (1000, header 8200)
#guard !futureTimeRule.check (1000, header 8201)
#guard futureTimeRule.check (1001, header 8201)
#guard futureTimeRule.check (1000, header 0)

/-! ### `bad-version` on mainnet -/

/-- A mainnet context at `height` for a header with the given version. -/
def versionContext (height : Nat) (version : UInt32) : HeaderContext :=
  ⟨height, [], header 0 version⟩

/-- Whether the mainnet version rule accepts `version` at `height`. -/
def mainnetVersionOk (height : Nat) (version : UInt32) : Bool :=
  HeaderVersionParams.mainnet.versionRule.check (versionContext height version)

#guard mainnetVersionOk 227930 1
#guard mainnetVersionOk 227930 0
#guard !mainnetVersionOk 227931 1
#guard mainnetVersionOk 227931 2
#guard mainnetVersionOk 363724 2
#guard !mainnetVersionOk 363725 2
#guard mainnetVersionOk 363725 3
#guard mainnetVersionOk 388380 3
#guard !mainnetVersionOk 388381 3
#guard mainnetVersionOk 388381 4
-- `nVersion` is signed: `0xffffffff` is -1 and `0x80000000` is the minimum.
#guard (header 0 0xffffffff).signedVersion == -1
#guard (header 0 0x80000000).signedVersion == -2147483648
#guard mainnetVersionOk 227930 0xffffffff
#guard !mainnetVersionOk 227931 0xffffffff
#guard !mainnetVersionOk 800000 0x80000000
#guard !mainnetVersionOk 800000 0xfffffff4
-- A BIP9 version word, top bits `001`, is positive and passes.
#guard mainnetVersionOk 800000 0x20000000
#guard mainnetVersionOk 800000 0x7fffffff

/-! ### The composed rule -/

/-- A stand-in for the required `nBits`, constant for these tests. -/
def requiredBits : HeaderContext → UInt32 := fun _ => 0x1d00ffff

/-- A context at height 400,000 over `eleven`, with the given header time,
version and `nBits`. -/
def fullContext (time : UInt32) (version : UInt32) (bits : UInt32) : HeaderContext :=
  ⟨400000, headers eleven, ⟨version, 0, 0, time, bits, 0⟩⟩

/-- The composed mainnet rule with the stand-in `nBits` at clock `now`. -/
def contextualOk (ctx : HeaderContext) (now : Nat) : Bool :=
  (HeaderContext.contextualRule requiredBits HeaderVersionParams.mainnet).check (ctx, now)

#guard contextualOk (fullContext 7 4 0x1d00ffff) 0
-- Each part rejects on its own.
#guard !contextualOk (fullContext 7 4 0x1d00fffe) 0
#guard !contextualOk (fullContext 6 4 0x1d00ffff) 0
#guard !contextualOk (fullContext 7 3 0x1d00ffff) 0
#guard !contextualOk (fullContext 7300 4 0x1d00ffff) 0
-- The same header is accepted once the clock has advanced.
#guard contextualOk (fullContext 7300 4 0x1d00ffff) 100
-- The chain rule does not read the clock.
#guard (HeaderContext.chainRule requiredBits HeaderVersionParams.mainnet).check
  (fullContext 7300 4 0x1d00ffff)

/-! ### The lock-time context -/

#guard (fullContext 7 4 0x1d00ffff).txContext == ⟨400000, 7, 6⟩

/-! ## Mainnet headers -/

/-- A header decoded from wire hex that consumes every byte, if any. -/
def headerOfHex? (hex : String) : Option BlockHeader :=
  match hexBytes? hex >>= Codec.decode (α := BlockHeader) with
  | some (decoded, []) => some decoded
  | _ => none

/-- Mainnet headers 156,103 to 156,124, oldest first, as raw wire hex. -/
def runHex : List String :=
  [-- 156103
   "010000006f48c1001c8d456a240e19048495a4a433c14e9a4fc11423070f000000000000e67a7ddb\
    f8233929b8b64d4041e1c347ebe00d9cadae36714f299c426a953838a849dc4eb1610f1ac7729278",
    -- 156104
    "01000000f4d4a9a4493ae5ad15bac8d9348962929222a00f97561c4bbc0d000000000000258b1f22\
     1be939f7927fbb88349085eb489bbb88039ad21395c4ee3e2360d856e64fdc4eb1610f1a0b35f6e0",
    -- 156105
    "0100000095e52e1ec45972e05ab2fb5a77abdadbd8eabd804c59ba839b0300000000000044a9cff3\
     dd897be48444f5c9b13716022d4132d271496117e8692da0420353248c50dc4eb1610f1a1fcba97c",
    -- 156106
    "01000000e271d8208bff0251952c0d360b33c55798c5a0e67a1348206508000000000000a77e2bd2\
     65ae47af9ee7ca1ebfa01cf524a4ea17cf12daaffa0e175de0c09e7eec50dc4eb1610f1a0893d8a0",
    -- 156107
    "010000007a06b44d6168c613d83c0b26e780ba91a84bb7397a97ec4fe90200000000000071c51eb9\
     115a18a702bb4c338aa49df5d5921308e72bf7278d4e62817090568b3751dc4eb1610f1a06aa6bef",
    -- 156108
    "01000000bbcf222cdfa3a27c081dd14700b876e42df1bf849c44489556000000000000000eb94749\
     37b72c84adc005e0d530b343976c45a7a4f28ee959f9a18dfbb536b2c455dc4eb1610f1a473d8425",
    -- 156109
    "010000009cb49f8f50f62f1443f33cb485695abf33b3fb0178ca0a3e8c0e00000000000028246b88\
     dff140b2d7473fc95ffde0d1a3955f82692425eaf3d9b88df09950977d58dc4eb1610f1a0cd2d844",
    -- 156110
    "01000000b362acca12586efb44fbc7da4f5f68523976890915b11734280f0000000000006fdba211\
     ee37db4220a05ab33b8f2c6248c140a5d8682e082764a720ece2114f1a5bdc4eb1610f1abbfd8d4d",
    -- 156111
    "01000000e8bae1041e5658bbdf41be5fb0cbd2df8f7786ee5ab2fd42160e00000000000067f4532a\
     bdb27c15af1a09828decb0e87f36e1f8fe3dc41e81382677296612e0745cdc4eb1610f1a6add60ec",
    -- 156112
    "01000000fafab113e6dddd53392a8e5aa98f8695479623b7966c94145008000000000000e25f22c2\
     233bef347fb2fb5b9cdad1794579cc8ac9d65a7cf3aca8f29955f34fe161dc4eb1610f1ab793f8de",
    -- 156113
    "01000000d1f0ec612e6fc65228237278f1b20c555e7cad8ddb6ef075f5010000000000001966183c\
     ce3e9cf65e4f43a415fbba54f57d65aeb59c0401792f52c3df736e62eb7ddc4eb1610f1a95e21d47",
    -- 156114
    "01000000f5687cf71d083d41ff5cb4cd311505079057ba60814bd697ff0e0000000000003d448993\
     800d73bcd133c42957e5e13096f6057335df1d05de144b854f34a49a1662dc4eb1610f1accd55997",
    -- 156115
    "01000000fd137669cc999714597b7f3eed904d826e26c6e0e4d6e9848300000000000000fa7e4cc6\
     7fcf9c726f92384616c8d283e70a63639c5b2c784b1ba611d15a082fd162dc4eb1610f1aecea774c",
    -- 156116
    "010000009136ec1f12725004fd1b4d769bdcd5175f67b18eb7908345f004000000000000fd380e3a\
     c65fad80200b1c040c412b967e5b6a05021865dce843eeb941df50c20f63dc4eb1610f1aaa203121",
    -- 156117
    "01000000d2816b5b783e5427fcbe7ff2bb7fb5295ed036d926c50e53b60a000000000000357495df\
     fd55adae3125dbf68c8c841e36e385151bf60e739766dda2831201f87366dc4eb1610f1ac79b54ca",
    -- 156118
    "010000002d74a83aaf615fa9c790b9c3aae01477e2ba451230bf7f429309000000000000fb42abe2\
     e38856a78f29b92f3974810db97caf0d1df3f9271c4148523ebf0b4d7b68dc4eb1610f1a29b9ea32",
    -- 156119
    "01000000e5632c7d1bfd825dc7767086879bd100a1588bf7872c770b18020000000000005b42bae7\
     1cada9a526b61d552b2c2f27bc220a31862bbfd6c2e731a04202fc8b296adc4eb1610f1a688192ae",
    -- 156120
    "01000000acb6a1bf5703fe57850a2e16deacd9d23fa2e2bb6fc574b80d0e00000000000035fd8695\
     2141d773eee6cdc550e3494a6636234fc842fb1eb1fa9b6338fc6050e06ddc4eb1610f1aa4ef1920",
    -- 156121
    "010000005f9bdfb489756e8dcb1690504178042bc4f0ab2673c8f5dda902000000000000c71b5f03\
     96a70ae3c6766aec0430f15ce2dbb831a9a354159ae10cb2dc9834b9476fdc4eb1610f1a8b3b34a0",
    -- 156122
    "010000002a19ee8dc4c9dac42ebc57c0fafa54a502e852276d5ab388800d000000000000e48b7fbd\
     ba367bbaf197b8262fa8b015a2b218af3e0eb0a3872ab8319bd8c7565b6fdc4eb1610f1a48da4648",
    -- 156123
    "01000000aa39d93556deb43ec2a0b4258e6be9ccf11d469a2800ff4d9d000000000000003a287cf3\
     fc51134b1a14794e071c32dbf2877e83a6ba180ca2c0e69ca3eddd669071dc4eb1610f1a2047cf7e",
    -- 156124
    "0100000049124ffc27a296072fa9e29bb5ba1bdcd11f6eaf42e62ab86102000000000000dd4a812d\
     9c7e8a28a2b8429368ac463dcfd2094791f66604e7c46d0310cbdc684976dc4eb1610f1afd0a6920"]

/-- Mainnet header 227930, with block hash
`0000000000000251b3834c8d5b9c041bfaa0fedb93c0f16099d0072ed6b629d6`. -/
def header227930Hex : String :=
  "02000000508e0eb3a93e3c52ce3009a710873080d2504368b5cfac39e40100000000000017336d33\
   ad3026c25665f304b193fea4443a335d75aaeba28a982e7f880212de1afd4f516e81021ac657cdda"

/-- Mainnet header 227931, with block hash
`000000000000024b89b42a942fe0d9fea3bb44ab7bd1b19115dd6a759c0808b8`. -/
def header227931Hex : String :=
  "02000000d629b6d62e07d09960f1c093dbfea0fa1b049c5b8d4c83b35102000000000000bad87c7c\
   d313c982787729637b1ff4651df74ee34803fe84af74b667f010a2b501fd4f516e81021a160a0594"

/-- Mainnet header 363724, with block hash
`00000000000000000fb32e0d606a42615d44d93449a36ba64ee018de6009f898`. -/
def header363724Hex : String :=
  "030000003e5bd2573f7c487fc783781e6f141744a5b80de4b80eb9010000000000000000cd6015c1\
   3d1a8f45d6caa2011c57b0ffb2ed8ef2e7a655803e0bcd43cb0b99d7bd3c97558e4116184ee86d03"

/-- Mainnet header 363725, with block hash
`00000000000000000379eaa19dce8c9b722d46ae6a57c2f1a988119488b50931`. -/
def header363725Hex : String :=
  "0300000098f80960de18e04ea66ba34934d9445d61426a600d2eb30f0000000000000000f0a873d7\
   86056f1060a9b1b35260e2c9e786bcb5daf7ce469feb5b159a1fec20d83c97558e411618ba119600"

/-- Mainnet header 388380, with block hash
`000000000000000009f886db2c7c12a497603e86378bace3ead93d350be3f38c`. -/
def header388380Hex : String :=
  "040000000edfc483c8413a405bf1d54944e6a5f38138ae400785fb0600000000000000004b06dcf6\
   91c3ecf5ddb88c5b42c74695715eb37bc42a20064c6bda679f21e9e7e9f96e564fe60d1882921919"

/-- Mainnet header 388381, with block hash
`000000000000000004c2b624ed5d7756c508d90fd0da2c7c679febfa6c4735f0`. -/
def header388381Hex : String :=
  "040000008cf3e30b353dd9eae3ac8b37863e6097a4127c2cdb86f80900000000000000004e85610c\
   67a3585e92ae56a8c1531a3039e5f194c5891ac79ae792c35f12021f5cfb6e564fe60d1818d3e3bc"

/-! ### A run of consecutive headers -/

/-- Headers 156,103 to 156,124, tip-first: the head is 156,124. -/
def run : List BlockHeader := (runHex.filterMap headerOfHex?).reverse

#guard run.length == 22
-- The run is hash-linked, anchored at 156,103's parent.
#guard match run.getLast? with
  | some bottom => decide (IsChain bottom.prevBlockHash run)
  | none => false
-- The tip is block 156,124 as the explorer names it.
#guard run.head?.map BlockHeader.hash ==
  some (hashOfDisplay "00000000000005e99e16780ae721b1ccfffc49f8de7eb715eb114135ab718e97")

/-- The header at `height`, for a height in the run. -/
def runAt (height : Nat) : Option BlockHeader := run[156124 - height]?

/-- The header context of the run's header at `height`, with every header of
the run below it as its predecessors. -/
def runContext (height : Nat) : HeaderContext :=
  ⟨height, run.drop (156124 - height + 1), (runAt height).getD (header 0)⟩

-- Block 156,114's timestamp is earlier than block 156,113's.
#guard match runAt 156113, runAt 156114 with
  | some parent, some child => child.time < parent.time
  | _, _ => false
-- Every header from 156,114 to 156,124 has its full eleven-header window in
-- the run and passes `time-too-old`.
#guard (List.range 11).all fun offset =>
  HeaderContext.timeAfterMedianRule.check (runContext (156114 + offset))
-- Across those headers the median time past does not decrease.
#guard (List.range 11).all fun offset =>
  medianTimePast (run.drop (11 - offset)) ≤ medianTimePast (run.drop (10 - offset))
-- The exact values around the out-of-order timestamp: the median time past
-- rises from 156,113 to 156,114 although the timestamp falls.
#guard medianTimePast (run.drop (156124 - 156113)) == 1323062724
#guard medianTimePast (run.drop (156124 - 156114)) == 1323063421
-- The median time past is non-decreasing, not increasing: 156,123 and 156,124
-- have the same value.
#guard medianTimePast (run.drop (156124 - 156123)) == 1323067945
#guard medianTimePast run == 1323067945

/-! ### The version boundaries -/

/-- The six boundary headers, decoded. -/
def boundary? : Option (List BlockHeader) :=
  [header227930Hex, header227931Hex, header363724Hex, header363725Hex, header388380Hex,
    header388381Hex].mapM headerOfHex?

/-- The boundary headers in order, or the empty list if one fails to decode. -/
def boundary : List BlockHeader := boundary?.getD []

#guard boundary.length == 6
-- Each activation header hashes to Core's block hash for that height, and the
-- header before it is its parent.
#guard match boundary with
  | [h227930, h227931, h363724, h363725, h388380, h388381] =>
    h227931.hash ==
        hashOfDisplay "000000000000024b89b42a942fe0d9fea3bb44ab7bd1b19115dd6a759c0808b8"
      && h363725.hash ==
        hashOfDisplay "00000000000000000379eaa19dce8c9b722d46ae6a57c2f1a988119488b50931"
      && h388381.hash ==
        hashOfDisplay "000000000000000004c2b624ed5d7756c508d90fd0da2c7c679febfa6c4735f0"
      && decide (h227931.Extends h227930)
      && decide (h363725.Extends h363724)
      && decide (h388381.Extends h388380)
  | _ => false

/-- Whether the mainnet version rule accepts `header` at `height`. -/
def mainnetHeaderVersionOk (height : Nat) (header : BlockHeader) : Bool :=
  HeaderVersionParams.mainnet.versionRule.check ⟨height, [], header⟩

-- Each real header passes at its height; each activation header with its
-- version lowered by one is rejected there, and accepted one height lower.
#guard match boundary with
  | [h227930, h227931, h363724, h363725, h388380, h388381] =>
    mainnetHeaderVersionOk 227930 h227930
      && mainnetHeaderVersionOk 227931 h227931
      && mainnetHeaderVersionOk 363724 h363724
      && mainnetHeaderVersionOk 363725 h363725
      && mainnetHeaderVersionOk 388380 h388380
      && mainnetHeaderVersionOk 388381 h388381
      && h227931.signedVersion == 2 && h363725.signedVersion == 3
      && h388381.signedVersion == 4
      && !mainnetHeaderVersionOk 227931 { h227931 with version := 1 }
      && mainnetHeaderVersionOk 227930 { h227931 with version := 1 }
      && !mainnetHeaderVersionOk 363725 { h363725 with version := 2 }
      && mainnetHeaderVersionOk 363724 { h363725 with version := 2 }
      && !mainnetHeaderVersionOk 388381 { h388381 with version := 3 }
      && mainnetHeaderVersionOk 388380 { h388381 with version := 3 }
  | _ => false
-- Block 227,931's timestamp is also earlier than its parent's.
#guard match boundary with
  | h227930 :: h227931 :: _ => h227931.time < h227930.time
  | _ => false

end Tests.HeaderTime
