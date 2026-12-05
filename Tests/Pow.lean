import BtcLean.Consensus.Pow.Work
import BtcLean.Consensus.Pow.EquivalentTime
import BtcLean.Consensus.Pow.DifficultyContext
import Tests.GoldenVectors
/-!
  # Proof-of-work vectors

  Checks the proof-of-work leaves against Bitcoin Core v28.0's unit tests and
  against real mainnet headers.

  The Core cases are every `SetCompact`/`GetCompact` check of
  `bignum_SetCompact` (`src/test/arith_uint256_tests.cpp:419-545`), and every
  case of `src/test/pow_tests.cpp` except the sanity checks of the non-mainnet
  chains (only the mainnet parameters are defined).
  `GetBlockProofEquivalentTime_test` draws its 1000 index triples at random;
  here they come from a fixed linear congruential generator, so the check
  is the same on every run. Each guard cites its Core test.

  The real headers are the genesis and block 170 headers already in
  `Tests/GoldenVectors.lean`, and two retargets: height 32256, the first
  retarget that changed the difficulty, and height 870912. For each retarget
  the vectors carry the last header of the period, the first header of the
  period (2015 blocks before the last), and the header at the boundary, each
  as its 80 bytes. The bytes were read from mempool.space's API and each
  header's double-SHA-256 was checked against the hash the explorer reports
  for the height; the guards below check that each decoded header hashes to
  that hash and that each boundary header extends the last header of its
  period. The heights themselves are not authenticated: nothing here checks
  that the first header is an ancestor of the last.
-/

namespace Tests.Pow

open BtcLean BtcLean.Serialize BtcLean.Consensus BtcLean.Consensus.Pow Tests.GoldenVectors

set_option linter.hashCommand false

/-! ## `bignum_SetCompact` (`arith_uint256_tests.cpp:419-545`) -/

/-- A `bignum_SetCompact` case: `SetCompact(nBits)` is `value` with flags
`negative` and `overflow`, and `GetCompact(negativeArg)` of the value is
`compact`. -/
def setCompactCase (nBits : UInt32) (value : Nat) (compact : UInt32) (negative overflow : Bool)
    (negativeArg : Bool := false) : Bool :=
  setCompact nBits == value && getCompact value negativeArg == compact &&
    compactNegative nBits == negative && compactOverflow nBits == overflow

#guard setCompactCase 0 0 0 false false
#guard setCompactCase 0x00123456 0 0 false false
#guard setCompactCase 0x01003456 0 0 false false
#guard setCompactCase 0x02000056 0 0 false false
#guard setCompactCase 0x03000000 0 0 false false
#guard setCompactCase 0x04000000 0 0 false false
#guard setCompactCase 0x00923456 0 0 false false
#guard setCompactCase 0x01803456 0 0 false false
#guard setCompactCase 0x02800056 0 0 false false
#guard setCompactCase 0x03800000 0 0 false false
#guard setCompactCase 0x04800000 0 0 false false
#guard setCompactCase 0x01123456 0x12 0x01120000 false false
-- `num = 0x80; GetCompact() == 0x02008000`: the sign bit is never set.
#guard getCompact 0x80 == 0x02008000
#guard setCompactCase 0x01fedcba 0x7e 0x01fe0000 true false (negativeArg := true)
#guard setCompactCase 0x02123456 0x1234 0x02123400 false false
#guard setCompactCase 0x03123456 0x123456 0x03123456 false false
#guard setCompactCase 0x04123456 0x12345600 0x04123456 false false
#guard setCompactCase 0x04923456 0x12345600 0x04923456 true false (negativeArg := true)
#guard setCompactCase 0x05009234 0x92340000 0x05009234 false false
#guard setCompactCase 0x20123456
  0x1234560000000000000000000000000000000000000000000000000000000000 0x20123456 false false
-- `SetCompact(0xff123456)`: overflow and not negative; Core checks no value.
#guard !compactNegative 0xff123456 && compactOverflow 0xff123456

/-! ## `pow_tests.cpp` -/

/-- A synthetic header with the given time and bits, as Core's tests build a
`CBlockIndex` from `nTime` and `nBits` alone. -/
def syntheticHeader (time bits : UInt32) : BlockHeader :=
  { version := 1, prevBlockHash := 0, merkleRoot := 0, time, bits, nonce := 0 }

/-- A natural number as a hash, little-endian as `ArithToUint256` writes it. -/
def hashOfNat (n : Nat) : Hash256 :=
  ⟨encodeBitVecLE 32 (BitVec.ofNat (8 * 32) n), encodeBitVecLE_length 32 _⟩

#guard hashToNat (hashOfNat 1) == 1
#guard hashToNat (hashOfNat (2 ^ 255 + 7)) == 2 ^ 255 + 7

-- `get_next_work` (`pow_tests.cpp:17-33`): blocks 30240 and 32255.
#guard PowParams.mainnet.calculateNextWorkRequired (syntheticHeader 1262152739 0x1d00ffff)
  (syntheticHeader 1261130161 0) == 0x1d00d86a
#guard PowParams.mainnet.permittedDifficultyTransition 32256 0x1d00ffff 0x1d00d86a

-- `get_next_work_pow_limit` (`pow_tests.cpp:36-47`): the limit caps the target.
#guard PowParams.mainnet.calculateNextWorkRequired (syntheticHeader 1233061996 0x1d00ffff)
  (syntheticHeader 1231006505 0) == 0x1d00ffff
#guard PowParams.mainnet.permittedDifficultyTransition 2016 0x1d00ffff 0x1d00ffff

-- `get_next_work_lower_limit_actual` (`pow_tests.cpp:50-64`): the timespan
-- is raised to a quarter of the target timespan.
#guard PowParams.mainnet.calculateNextWorkRequired (syntheticHeader 1279297671 0x1c05a3f4)
  (syntheticHeader 1279008237 0) == 0x1c0168fd
#guard PowParams.mainnet.permittedDifficultyTransition 68544 0x1c05a3f4 0x1c0168fd
#guard !PowParams.mainnet.permittedDifficultyTransition 68544 0x1c05a3f4 (0x1c0168fd - 1)

-- `get_next_work_upper_limit_actual` (`pow_tests.cpp:67-81`): the timespan
-- is lowered to four times the target timespan.
#guard PowParams.mainnet.calculateNextWorkRequired (syntheticHeader 1269211443 0x1c387f6f)
  (syntheticHeader 1263163443 0) == 0x1d00e1fd
#guard PowParams.mainnet.permittedDifficultyTransition 46368 0x1c387f6f 0x1d00e1fd
#guard !PowParams.mainnet.permittedDifficultyTransition 46368 0x1c387f6f (0x1d00e1fd + 1)

-- `CheckProofOfWork_test_negative_target` (`pow_tests.cpp:83-91`).
#guard getCompact PowParams.mainnet.powLimit true == 0x1d80ffff
#guard !PowParams.mainnet.checkProofOfWork (hashOfNat 1)
  (getCompact PowParams.mainnet.powLimit true)

-- `CheckProofOfWork_test_overflow_target` (`pow_tests.cpp:93-100`).
#guard !PowParams.mainnet.checkProofOfWork (hashOfNat 1) (~~~0x00800000)

-- `CheckProofOfWork_test_too_easy_target` (`pow_tests.cpp:102-112`).
#guard !PowParams.mainnet.checkProofOfWork (hashOfNat 1)
  (getCompact (PowParams.mainnet.powLimit * 2))

-- `CheckProofOfWork_test_biger_hash_than_target` (`pow_tests.cpp:114-124`).
#guard !PowParams.mainnet.checkProofOfWork (hashOfNat (PowParams.mainnet.powLimit * 2))
  (getCompact PowParams.mainnet.powLimit)

-- `CheckProofOfWork_test_zero_target` (`pow_tests.cpp:126-135`).
#guard !PowParams.mainnet.checkProofOfWork (hashOfNat 0) (getCompact 0)

-- `ChainParams_MAIN_sanity` (`pow_tests.cpp:159-189`), less the genesis hash
-- check, which `Tests/GoldenVectors.lean` covers: the timespan is a multiple
-- of the spacing, and the limit times four timespans does not overflow.
#guard PowParams.mainnet.targetTimespan % PowParams.mainnet.targetSpacing == 0
#guard decide (PowParams.mainnet.powLimit <
  (2 ^ 256 - 1) / (PowParams.mainnet.targetTimespan * 4))

/-! ## Block work -/

-- The work of a difficulty-1 header is `0x100010001`, mainnet's genesis
-- chain work.
#guard blockProof 0x1d00ffff == 0x100010001
#guard blockProof 0x1d00ffff == workOfTarget (setCompact 0x1d00ffff)
#guard blockProof 0 == 0 && blockProof 0x04923456 == 0 && blockProof 0xff123456 == 0

/-! ## `GetBlockProofEquivalentTime_test` (`pow_tests.cpp:137-157`) -/

/-- The time of block `i` of Core's synthetic chain: `1269211443 + i * 600`. -/
def equivalentTimeBlockTime (i : Nat) : UInt32 :=
  UInt32.ofNat (1269211443 + i * PowParams.mainnet.targetSpacing)

/-- The `nChainWork` of the 10000 blocks of Core's synthetic chain, all with
bits `0x207fffff`: block `i` holds the work of block `i - 1` plus that
block's proof, and block 0 holds zero, as the test assigns it. -/
def equivalentTimeChainWork : Array Nat :=
  (List.range 9999).foldl (fun works _ => works.push (works.back! + blockProof 0x207fffff)) #[0]

/-- The index triples standing in for Core's 1000 `InsecureRandRange(10000)`
draws: a 64-bit linear congruential generator (Knuth's MMIX constants) from
seed 1, each index the high 32 bits of a state modulo 10000. The draws are
fixed so the check is reproducible; Core's are random per run. -/
def equivalentTimeIndices : List (Nat × Nat × Nat) :=
  let step (x : Nat) : Nat := (6364136223846793005 * x + 1442695040888963407) % 2 ^ 64
  let index (x : Nat) : Nat := x / 2 ^ 32 % 10000
  ((List.range 1000).foldl (fun (acc : List (Nat × Nat × Nat) × Nat) _ =>
    let x₁ := step acc.2
    let x₂ := step x₁
    let x₃ := step x₂
    ((index x₁, index x₂, index x₃) :: acc.1, x₃)) ([], 1)).1

-- The synthetic chain has 10000 blocks and each block adds work 2.
#guard equivalentTimeChainWork.size == 10000 && blockProof 0x207fffff == 2
#guard equivalentTimeIndices.length == 1000

-- For each triple `(p1, p2, p3)` the equivalent time from `p2` to `p1` at the
-- tip `p3` is the difference of their block times. The tip enters only
-- through its bits, which are `0x207fffff` for every block.
#guard equivalentTimeIndices.all fun (i₁, i₂, _) =>
  PowParams.mainnet.blockProofEquivalentTime equivalentTimeChainWork[i₁]!
    equivalentTimeChainWork[i₂]! 0x207fffff ==
    some ((equivalentTimeBlockTime i₁).toNat - (equivalentTimeBlockTime i₂).toNat : Int)

/-! ## Real headers -/

/-- Decode a header from hex, requiring all 80 bytes consumed. -/
def headerOfHex (hex : String) : Option BlockHeader :=
  match hexBytes? hex >>= Codec.decode (α := BlockHeader) with
  | some (h, []) => some h
  | _ => none

/-- The genesis header: the first 80 bytes of the genesis block. -/
def genesisHeader : Option BlockHeader :=
  (hexBytes? genesisBlockHex).bind fun bs =>
    (Codec.decode (α := BlockHeader) (bs.take 80)).map Prod.fst

/-- Block 170's header: the first 80 bytes of block 170. -/
def block170Header : Option BlockHeader :=
  (hexBytes? block170Hex).bind fun bs =>
    (Codec.decode (α := BlockHeader) (bs.take 80)).map Prod.fst

-- The genesis and block 170 headers satisfy the mainnet proof-of-work rule.
#guard match genesisHeader, block170Header with
  | some g, some b =>
    g.hash == hashOfDisplay "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f"
    && PowParams.mainnet.proofOfWorkRule.check g && PowParams.mainnet.proofOfWorkRule.check b
    && PowParams.mainnet.deriveTarget g.bits == some (setCompact 0x1d00ffff)
  | _, _ => false

-- A header whose nonce is changed no longer satisfies the rule.
#guard match genesisHeader with
  | some g => !PowParams.mainnet.proofOfWorkRule.check { g with nonce := g.nonce + 1 }
  | none => false

/-- Block 30240's header, the first of the period ending at 32255. -/
def header30240 : String :=
  "01000000e6bf7fd7f7790a63786faa878d0dc7fd8f2ff365732e45862c66075100000000\
   700d342f65c7b6834dffb615358a1897016f0448913372190cbe3d27a4b53355b1512b4b\
   ffff001dbfb02519"

/-- Block 32255's header, the last of its period. -/
def header32255 : String :=
  "0100000049c1daab3b6536ff1b2633c3a316a6e06ec287676cdeec4ca7baae6b00000000\
   ac10b36b8f354b3353207de15940a5edbc05bb8364af75b4b5409e7823f2b48923ec3a4b\
   ffff001dbd5fa412"

/-- Block 32256's header, the first retarget that changed the difficulty. -/
def header32256 : String :=
  "010000004b0360d834a330ec7833e30e1f523ee05a0793361e29a73421964f9800000000\
   27b64a020af294e903feed93768705336a20090612a043f47af462a2f5e5b564f8ee3a4b\
   6ad8001dd3a43707"

/-- Block 868896's header, the first of the period ending at 870911. -/
def header868896 : String :=
  "00e00020f68cc46000a915517d0b71e3c400ececa15a76baceb401000000000000000000\
   75fb4eeb658f8fe0e8d43f18252d7ce516f209e9844086a880546271e506d864784a2967\
   e4c4021745465926"

/-- Block 870911's header, the last of its period. -/
def header870911 : String :=
  "0060e626543ef28ad5a165c0b759d97e5a47162e9f51ac0a360f02000000000000000000\
   bb2b229f8c26b24a5a77ce52593b3949681b4c5821b53f09396404b424b1602ed0a13b67\
   e4c40217c2ed2fa7"

/-- Block 870912's header, a recent retarget. -/
def header870912 : String :=
  "00400120cf64d36a1cc69a0c28353dd122b987da0cce1a66f32600000000000000000000\
   5889e289fd6d4ad636c6a1cd8138c6b6e6f4475e706b01455545559c83cf172ea4a63b67\
   70c00217063bb1cd"

/-- The checks of one retarget: the three headers hash to the explorer's
hashes, the boundary header extends the last header and satisfies the
proof-of-work rule, its bits are `calculateNextWorkRequired` of the last and
first headers of the period, the transition is permitted, and the
required-bits rule accepts it after the last header at `lastHeight`. The
header list given to the rule holds the last header, 2014 copies of it in
place of the blocks between, and the first header: the rule reads only the
head and the header 2015 back (`getNextWorkRequired_eq_of_head_eq`). -/
def retargetChecksOut (lastHeight : Nat) (firstHex lastHex nextHex : String)
    (firstHash lastHash nextHash : String) : Bool :=
  match headerOfHex firstHex, headerOfHex lastHex, headerOfHex nextHex with
  | some first, some last, some next =>
    let prev := last :: List.replicate 2014 last ++ [first]
    first.hash == hashOfDisplay firstHash && last.hash == hashOfDisplay lastHash
    && next.hash == hashOfDisplay nextHash
    && decide (next.Extends last)
    && PowParams.mainnet.proofOfWorkRule.check next
    && PowParams.mainnet.calculateNextWorkRequired last first == next.bits
    && PowParams.mainnet.permittedDifficultyTransition (lastHeight + 1) last.bits next.bits
    && PowParams.mainnet.requiredBitsRule.check ⟨lastHeight, prev, next⟩
    -- The last header's own bits are not the required bits at the boundary.
    && !PowParams.mainnet.requiredBitsRule.check ⟨lastHeight, prev, last⟩
    -- With one header fewer the rule cannot reach the first header.
    && !PowParams.mainnet.requiredBitsRule.check ⟨lastHeight, prev.dropLast, next⟩
  | _, _, _ => false

#guard retargetChecksOut 32255 header30240 header32255 header32256
  "000000000fa8bfa0f0dd32f956b874b2c7f1772c5fbedcb1b35e03335c7fb0a8"
  "00000000984f962134a7291e3693075ae03e521f0ee33378ec30a334d860034b"
  "000000004f2886a170adb7204cb0c7a824217dd24d11a74423d564c4e0904967"

#guard retargetChecksOut 870911 header868896 header870911 header870912
  "000000000000000000016e7876baaa1abc84e3546eec8b17c131f0055884b05e"
  "0000000000000000000026f3661ace0cda87b922d13d35280c9ac61c6ad364cf"
  "00000000000000000002a03c3492b00b1026522bf21d543264f63ffbe15c1cbf"

-- The bits of the two retargets.
#guard (headerOfHex header32256).map (·.bits) == some 0x1d00d86a
#guard (headerOfHex header870912).map (·.bits) == some 0x1702c070

-- Off a boundary the required bits are the previous header's: block 32256
-- after block 32255 at height 32254 would need 32255's bits.
#guard match headerOfHex header32255, headerOfHex header32256 with
  | some last, some next =>
    !PowParams.mainnet.requiredBitsRule.check ⟨32254, [last], next⟩
    && PowParams.mainnet.requiredBitsRule.check ⟨32254, [last], { next with bits := last.bits }⟩
  | _, _ => false

end Tests.Pow
