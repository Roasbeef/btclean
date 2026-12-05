import BtcLean
import Tests.GoldenVectors
/-!
  # Mainnet chain parameters

  Checks `ChainParams.mainnet` against Bitcoin Core v28.0's `CMainParams`
  (`src/kernel/chainparams.cpp`) and `src/validation.cpp`:

  * `mainnet.genesis` encodes to exactly the genesis block bytes of
    `Tests/GoldenVectors.lean` (fetched from blockstream.info), so the block
    built from Core's `CreateGenesisBlock` arguments and the block on the
    chain are the same 285 bytes.
  * The genesis scriptSig is the serialization of
    `CScript() << 486604799 << CScriptNum(4) << <headline>`
    (`chainparams.cpp:45`), built here from `ScriptNum.encode` and
    `pushEncoding`; `486604799` is above 16, so `push_int64` pushes its
    Script number bytes. The headline bytes are the UTF-8 bytes of Core's
    `pszTimestamp` string, and the output script is
    `CScript() << <key> << OP_CHECKSIG` (`chainparams.cpp:73-74`).
  * Every stored hash equals Core's display hex reversed.
  * The plain numbers are Core's.
-/

namespace Tests.ChainParams

open BtcLean BtcLean.Consensus BtcLean.Script BtcLean.Serialize Tests.GoldenVectors
open BtcLean.Consensus.ChainParams

set_option linter.hashCommand false

-- The genesis block built from Core's arguments encodes to the chain's bytes.
#guard some (Codec.encode mainnet.genesis) == hexBytes? genesisBlockHex

-- The genesis scriptSig is `CScript() << 486604799 << CScriptNum(4) << headline`.
#guard genesisInput.scriptSig.code.val ==
  pushEncoding (ScriptNum.encode 486604799) ++ pushEncoding (ScriptNum.encode 4) ++
    pushEncoding genesisTimestamp

-- The headline bytes are Core's `pszTimestamp`.
#guard genesisTimestamp ==
  "The Times 03/Jan/2009 Chancellor on brink of second bailout for banks".toUTF8.toList

-- The output script is `CScript() << key << OP_CHECKSIG`.
#guard genesisOutput.scriptPubKey.code.val == pushEncoding genesisOutputKey ++ [0xac]

-- The hashes are Core's display hex reversed.
#guard mainnetGenesisHash ==
  hashOfDisplay "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f"
#guard mainnetGenesisMerkleRoot ==
  hashOfDisplay "4a5e1e4baab89f3a32518a88c31bc87f618f76673e2cc77ab2127b7afdeda33b"
#guard mainnet.bip34Hash ==
  hashOfDisplay "000000000000024b89b42a942fe0d9fea3bb44ab7bd1b19115dd6a759c0808b8"
#guard mainnet.bip30Repeats ==
  [(91842, hashOfDisplay "00000000000a4d0a398161ffc163c503763b1f4360639393e0e4c8e300e0caec"),
    (91880, hashOfDisplay "00000000000743f190a18c5577a3c2d2a1f610ae9601ac046a38084ccb7cd721")]

-- The numbers are Core's.
#guard mainnet.subsidyHalvingInterval == 210000
#guard mainnet.bip34Height == 227931
#guard mainnet.bip34ImpliesBip30Limit == 1983702
#guard mainnet.scriptFlags.segwitHeight == 481824

end Tests.ChainParams
