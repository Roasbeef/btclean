import BtcLean
import Tests.GoldenVectors
/-!
  # Testnet3, testnet4, signet and regtest parameters

  Checks the parameter sets of `BtcLean/Consensus/Networks/` against Bitcoin
  Core v28.0's `src/kernel/chainparams.cpp`:

  * Every stored hash equals Core's display hex reversed, and the signet
    challenge is Core's hex.
  * The testnet4 genesis scriptSig is the serialization of
    `CScript() << 486604799 << CScriptNum(4) << <message>` and its output
    script that of `CScript() << <33 zero bytes> << OP_CHECKSIG`
    (`chainparams.cpp:45, 353-354`).
  * Each limit is Core's `powLimit` hex, and the plain numbers are Core's.
  * Core's `sanity_check_chainparams` (`src/test/pow_tests.cpp:159-184`) for
    every network: the genesis header hashes to the asserted hash (a kernel
    theorem in each network module; here the hash is also evaluated), the
    target timespan is a multiple of the spacing, the genesis bits decode to
    a target that is not negative, not zero, does not overflow, and is at
    most the limit, and, unless the network sets `fPowNoRetargeting`, the
    limit is below `(2 ^ 256 - 1) / (4 * nPowTargetTimespan)`.
  * The script flags each network selects at its activation heights.
  * The BIP94 timewarp check, part of the header rule, on a regtest chain
    mined here: a header at the period boundary 144 timestamped 601 seconds
    before its parent fails `headerRule`, and passes it with
    `enforceBip94` cleared, so the timewarp check is what rejects it; at
    600 seconds before, it passes. The earlier form `headerRuleBip94`
    agrees with `headerRule` on these inputs.

  The header rule on real testnet3 and testnet4 headers, including
  minimum-difficulty blocks, runs under `lake test`
  (`Tests/NetworkHeaders.lean`), since the headers are fetched.
-/

namespace Tests.Networks

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow BtcLean.Script BtcLean.Serialize
open Tests.GoldenVectors

set_option linter.hashCommand false

/-- A big-endian hex string as a natural number. -/
def natOfHex (s : String) : Nat :=
  ((hexBytes? s).getD []).foldl (fun acc b => acc * 256 + b.toNat) 0

/-! ## Hashes and numbers -/

#guard ChainParams.testnet3GenesisHash ==
  hashOfDisplay "000000000933ea01ad0ee984209779baaec3ced90fa3f408719526f8d77f4943"
#guard ChainParams.testnet3Bip34Hash ==
  hashOfDisplay "0000000023b3a96d3484e5abb3755c413e7d41500f8e2a5c3f0dd01299cd8ef8"
#guard ScriptFlagParams.testnet3Bip16ExceptionHash ==
  hashOfDisplay "00000000dd30457c001f4095d208cc1296b0eed002427aa599874af7a432b105"
#guard ChainParams.testnet4GenesisHash ==
  hashOfDisplay "00000000da84f2bafbbc53dee25a72ae507ff4914b867c565be350b0da8bf043"
#guard ChainParams.testnet4GenesisMerkleRoot ==
  hashOfDisplay "7aa0a7ae1e223414cb807e40cd57e667b718e42aaf9306db9102fe28912b7b4e"
#guard ChainParams.signetGenesisHash ==
  hashOfDisplay "00000008819873e925422c1ff0f99f7cc9bbb232af63a077a480a3633bee1ef6"
#guard ChainParams.regtestGenesisHash ==
  hashOfDisplay "0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206"

-- Each genesis header hashes to its asserted hash (also kernel theorems).
#guard ChainParams.testnet3.genesis.header.hash == ChainParams.testnet3GenesisHash
#guard ChainParams.testnet4.genesis.header.hash == ChainParams.testnet4GenesisHash
#guard ChainParams.signet.genesis.header.hash == ChainParams.signetGenesisHash
#guard ChainParams.regtest.genesis.header.hash == ChainParams.regtestGenesisHash

-- The signet challenge is Core's hex (`chainparams.cpp:415`).
#guard some ChainParams.defaultSignetChallenge == hexBytes?
  ("512103ad5e0edad18cb1f0fc0d28a3d4f1f3e445640337489abb10404f2d1e086be43021" ++
    "0359ef5021964fe22d6f8e05b2463c9540ce96883fe3b278760f048f5189f2e6c452ae")

-- The testnet4 genesis scriptSig and output script are Core's `CScript`s.
#guard ChainParams.testnet4GenesisInput.scriptSig.code.val ==
  pushEncoding (ScriptNum.encode 486604799) ++ pushEncoding (ScriptNum.encode 4) ++
    pushEncoding ChainParams.testnet4GenesisMessage
#guard ChainParams.testnet4GenesisMessage ==
  "03/May/2024 000000000000000000001ebd58c244970b3aa9d783bb001011fbe8ea8e98e00e".toUTF8.toList
#guard ChainParams.testnet4GenesisOutput.scriptPubKey.code.val ==
  pushEncoding (List.replicate 33 0) ++ [0xac]

-- The limits are Core's `powLimit` hex.
#guard PowParams.testnet3.powLimit ==
  natOfHex "00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
#guard PowParams.testnet4.powLimit ==
  natOfHex "00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
#guard PowParams.signet.powLimit ==
  natOfHex "00000377ae000000000000000000000000000000000000000000000000000000"
#guard PowParams.regtest.powLimit ==
  natOfHex "7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"

-- The numbers are Core's.
#guard ChainParams.testnet3.bip34Height == 21111
#guard ChainParams.testnet4.bip34Height == 1 && ChainParams.testnet4.bip34Hash == 0
#guard ChainParams.signet.bip34Height == 1 && ChainParams.signet.bip34Hash == 0
#guard ChainParams.regtest.bip34Height == 1 && ChainParams.regtest.bip34Hash == 0
#guard ChainParams.regtest.subsidyHalvingInterval == 150
#guard [ChainParams.testnet3, ChainParams.testnet4, ChainParams.signet].all
  (·.subsidyHalvingInterval == 210000)
#guard [ChainParams.testnet3, ChainParams.testnet4, ChainParams.signet, ChainParams.regtest].all
  fun p => p.bip30Repeats == ChainParams.mainnet.bip30Repeats &&
    p.bip34ImpliesBip30Limit == 1983702
#guard PowParams.regtest.interval == 144

/-! ## Core's `sanity_check_chainparams` -/

/-- The checks of `sanity_check_chainparams` other than the genesis hash
(`pow_tests.cpp:167-183`). -/
def sane (p : PowParams) (genesis : BlockHeader) : Bool :=
  p.targetTimespan % p.targetSpacing == 0
    && !compactNegative genesis.bits && setCompact genesis.bits != 0
    && !compactOverflow genesis.bits && setCompact genesis.bits ≤ p.powLimit
    && (p.noRetargeting || decide (p.powLimit < (2 ^ 256 - 1) / (p.targetTimespan * 4)))

#guard sane PowParams.mainnet ChainParams.mainnet.genesis.header
#guard sane PowParams.testnet3 ChainParams.testnet3.genesis.header
#guard sane PowParams.testnet4 ChainParams.testnet4.genesis.header
#guard sane PowParams.signet ChainParams.signet.genesis.header
#guard sane PowParams.regtest ChainParams.regtest.genesis.header
-- Regtest passes only because Core skips the overflow check under
-- `fPowNoRetargeting`: its limit is above the bound.
#guard !decide (PowParams.regtest.powLimit < (2 ^ 256 - 1) / (PowParams.regtest.targetTimespan * 4))

/-! ## Script flags -/

-- The mainnet flag function is unchanged at the heights `Tests/BlockScriptFlags.lean` uses.
#guard ScriptFlagParams.mainnet.heightFlags 363724 == ScriptFlagParams.defaultFlags
#guard ScriptFlagParams.mainnet.heightFlags 481824 == Flags.all

-- Testnet3: each buried deployment switches on at its height.
#guard ScriptFlagParams.testnet3.heightFlags 330775 == ScriptFlagParams.defaultFlags
#guard ScriptFlagParams.testnet3.heightFlags 330776 ==
  { ScriptFlagParams.defaultFlags with derSig := true }
#guard ScriptFlagParams.testnet3.heightFlags 581885 ==
  { ScriptFlagParams.defaultFlags with derSig := true, checkLockTimeVerify := true }
#guard ScriptFlagParams.testnet3.heightFlags 770112 == { Flags.all with nullDummy := false }
#guard ScriptFlagParams.testnet3.heightFlags 834623 == { Flags.all with nullDummy := false }
#guard ScriptFlagParams.testnet3.heightFlags 834624 == Flags.all
-- Testnet3's BIP16 exception block is checked under no flag.
#guard ScriptFlagParams.testnet3.blockScriptFlags 100000
  ScriptFlagParams.testnet3Bip16ExceptionHash == Flags.none

-- Testnet4 and signet: every flag from height 1; genesis gets P2SH, WITNESS
-- and TAPROOT only.
#guard ScriptFlagParams.testnet4.heightFlags 0 == ScriptFlagParams.defaultFlags
#guard ScriptFlagParams.testnet4.heightFlags 1 == Flags.all
#guard ScriptFlagParams.signet.heightFlags 0 == ScriptFlagParams.defaultFlags
#guard ScriptFlagParams.signet.heightFlags 1 == Flags.all

-- Regtest: NULLDUMMY from genesis (segwit at 0), the rest from height 1.
#guard ScriptFlagParams.regtest.heightFlags 0 ==
  { ScriptFlagParams.defaultFlags with nullDummy := true }
#guard ScriptFlagParams.regtest.heightFlags 1 == Flags.all

/-! ## The timewarp check on a regtest chain -/

/-- The first nonce from 0 at which `header` passes regtest proof of work, or
the header unchanged when none of the first 1000 does. -/
def solve (header : BlockHeader) : BlockHeader :=
  ((List.range 1000).map (fun n => { header with nonce := UInt32.ofNat n })).find?
    (fun h => PowParams.regtest.checkProofOfWork h.hash h.bits) |>.getD header

/-- A version-4 regtest child of `parent` at `time` with the limit's bits. -/
def child (parent : BlockHeader) (time : UInt32) : BlockHeader :=
  solve ⟨4, parent.hash, 0, time, 0x207fffff, 0⟩

/-- A tip-first regtest chain of `count` headers on the genesis header, one
every 600 seconds. -/
def chain : Nat → List BlockHeader
  | 0 => [HeaderChainParams.regtest.genesis]
  | count + 1 =>
    let below := chain count
    child (below.headD HeaderChainParams.regtest.genesis)
      (HeaderChainParams.regtest.genesis.time + 600 * UInt32.ofNat (count + 1)) :: below

/-- Heights 0 to 143 of a regtest chain. -/
def chain143 : List BlockHeader := chain 143

-- The chain is a valid header chain. None of its headers is at a period
-- boundary, so the timewarp check does not apply to any of them.
#guard chain143.length == 144
#guard HeaderChainParams.regtest.checkHeaderChain chain143
#guard chain143.tail.all fun h => PowParams.regtest.checkProofOfWork h.hash h.bits

/-- The header at height 144 timestamped `back` seconds before its parent. -/
def boundary (back : UInt32) : BlockHeader :=
  child (chain143.headD HeaderChainParams.regtest.genesis)
    ((chain143.headD HeaderChainParams.regtest.genesis).time - back)

/-- The regtest header chain parameters with BIP94 cleared. -/
def regtestWithoutBip94 : HeaderChainParams :=
  { HeaderChainParams.regtest with pow := { PowParams.regtest with enforceBip94 := false } }

-- 601 seconds before its parent: the header rule rejects it, and with BIP94
-- cleared it accepts it, so the timewarp check is the conjunct that fails.
#guard !HeaderChainParams.regtest.headerRule.check (chain143, boundary 601)
#guard regtestWithoutBip94.headerRule.check (chain143, boundary 601)
#guard !(HeaderContext.timewarpRule PowParams.regtest).check
  (HeaderContext.onTop chain143 (boundary 601))
-- 600 seconds before its parent: the header rule accepts it.
#guard HeaderChainParams.regtest.headerRule.check (chain143, boundary 600)
-- The same header off a boundary, at height 143, is not subject to the
-- check.
#guard HeaderChainParams.regtest.headerRule.check
  (chain143.tail, child (chain143.tail.headD HeaderChainParams.regtest.genesis)
    ((chain143.tail.headD HeaderChainParams.regtest.genesis).time - 601))
-- The earlier form agrees with the header rule on these inputs.
#guard HeaderChainParams.regtest.headerRuleBip94.check (chain143, boundary 601) ==
  HeaderChainParams.regtest.headerRule.check (chain143, boundary 601)
#guard HeaderChainParams.regtest.headerRuleBip94.check (chain143, boundary 600) ==
  HeaderChainParams.regtest.headerRule.check (chain143, boundary 600)

end Tests.Networks
