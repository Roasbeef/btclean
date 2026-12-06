import Tests.BlockFixtures
import Tests.PinnedFixture
import BtcLean.Consensus.ConnectBlockFast
/-!
  # Connecting mainnet blocks from genesis

  `connectBlockVerdict PowParams.mainnet ChainParams.mainnet` folded over
  mainnet blocks 1 to 14,131, every block of the fixture, from the genesis
  state. Every block must connect; the fold stops at the first that does not
  and names the failed rule. At the end the genesis coinbase output must be
  absent from the coin set, and the set must be worth exactly 50 BTC per
  connected block.

  The fold runs through `fastConnectBlockVerdict`
  (`Consensus/ConnectBlockFast.lean`), which keeps the coin set in a hash map
  and is proved to give the same verdict and successor as
  `connectBlockVerdict` (`fastConnectBlockVerdict_toChainState`). Folding
  `connectBlockVerdict` itself costs time quadratic in the height, because
  its `Finmap` coin set has linear lookups: about 5 minutes 20 seconds for
  these blocks, against about 23 seconds here on an Apple-silicon laptop
  (measured once). Most of the remaining time is signature checks, which run
  the Jacobian scalar multiplication of `Secp256k1/Jacobian.lean`.

  ## The blocks

  The blocks come from btcd's test data file
  `blockchain/testdata/blk_0_to_14131.dat` at btcd commit `ebc93a34`: Bitcoin
  Core's block-file format, each record the network magic `f9beb4d9`, a
  4-byte little-endian length, and the raw block, in height order, followed
  by zero padding to 16 MiB. It is fetched on first run into the gitignored
  `Tests/fixtures/` and pinned by its SHA-256, like the other downloaded
  fixtures (`Tests/PinnedFixture.lean`).

  The file is not trusted for the claim that these are mainnet blocks. The
  first block must be `ChainParams.mainnetGenesis`, field for field, and the
  header rule of every later block checks that it extends the previous one by
  hash and satisfies mainnet proof of work at the required bits, so the file
  can only be the mainnet chain up to a chain of the same work. Block 1's
  header must also be the inline golden vector of `Tests/GoldenVectors.lean`.

  ## What the fold covers

  Through block 4,032, 43 blocks carry 58 transactions other than the
  coinbase, the first in block 170; through block 14,131, 88 blocks carry
  115. They exercise the input, fee, coinbase-amount, signature-operation
  and script rules on real spends of pay-to-public-key coins. The fold also
  crosses the retargets at 2,016 to 12,096, checks the median-time-past
  rule on every header and BIP30 on every block (enforced at every height
  here), and starts from the genesis special
  case: the genesis coinbase is never in the coin set.

  Not reached at these heights: BIP34 (227,931), DERSIG (363,725),
  CHECKLOCKTIMEVERIFY (388,381), BIP68 and BIP113 (419,328), SegWit and its
  witness rule (481,824), the two BIP30 exception blocks (91,842 and
  91,880), and the script flag exception blocks (170,060 and 692,261).
  `Tests/SoftForkBlocks.lean` connects the real blocks at each of those
  heights except 481,824 through `connectBlockVerdict`, each from a state
  holding the real headers its rules read and only the coins it spends.
  Every rule also runs on the synthetic chain of `Tests/ConnectBlock.lean`.

  ## Negative cases

  At height 170, before the real block is connected, mutations are connected
  in its place and must fail with the named rule. A mutated block changes
  its header's hash, which then misses mainnet proof of work, so mutations
  below the header keep the header and mutate either the transactions
  without fixing the merkle root, or the state:

  * a changed nonce, and a changed time: `header`. Both change the header's
    hash, which then misses mainnet proof of work, so neither isolates a
    header rule; the changed time is below the median time past, but the
    case does not test that rule. The synthetic chain of
    `Tests/ConnectBlock.lean` has the case that isolates the
    median-time-past rule: its time-mutated header still meets the easy
    proof-of-work target there, which the test checks;
  * a coinbase output changed, the header unchanged: `stateless`;
  * the set already holds the coinbase's first outpoint: `bad-txns-BIP30`;
  * the coin the spend reads (block 9's coinbase output) removed from the
    set, or restamped as a coinbase output 99 blocks deep: `inputs`;
  * that coin's public key changed in one byte: `scripts`.

  The negative cases call `connectBlockVerdict` itself, on the abstraction of
  the fast state at height 170.

  The fee, coinbase-amount, BIP34, BIP68 and signature-operation groups need
  blocks whose header changes, so their negative cases are on the synthetic
  chain of `Tests/ConnectBlock.lean`.
-/

namespace Tests.MainnetFold

open BtcLean BtcLean.Consensus BtcLean.Serialize
open Tests.GoldenVectors Tests.BlockFixtures

/-- The fixture's local name under `Tests/fixtures/`. -/
def fixtureName : String := "btcd-blk_0_to_14131.dat"

/-- The fixture's URL, at a btcd commit. -/
def fixtureUrl : String :=
  "https://raw.githubusercontent.com/btcsuite/btcd/ebc93a34ce31121bc6e9bf7c8feff66fbf5d7fa6/" ++
    "blockchain/testdata/blk_0_to_14131.dat"

/-- The SHA-256 of the fixture file. -/
def fixtureSha256 : String :=
  "2e0e722d5ebe84dbc2155d343ed805cab647cbf3a45c1e3ee39b2175439fdd6e"

/-- The mainnet network magic as Core's block files store it, `f9beb4d9`,
read as a little-endian 32-bit number. -/
def mainnetMagic : UInt32 := 0xd9b4bef9

/-- The little-endian 32-bit number at `offset`. -/
def readUInt32LE (bytes : ByteArray) (offset : Nat) : UInt32 :=
  (bytes.get! offset).toUInt32 ||| ((bytes.get! (offset + 1)).toUInt32 <<< 8) |||
    ((bytes.get! (offset + 2)).toUInt32 <<< 16) ||| ((bytes.get! (offset + 3)).toUInt32 <<< 24)

/-- Split a block file into its blocks, stopping at the first record without
the magic; each block must decode with no byte left over. -/
partial def readBlocks (bytes : ByteArray) : Except String (Array Block) :=
  go 0 #[]
where
  /-- Read the records from `offset` on. -/
  go (offset : Nat) (acc : Array Block) : Except String (Array Block) :=
    if offset + 8 > bytes.size || readUInt32LE bytes offset != mainnetMagic then
      .ok acc
    else
      let size := (readUInt32LE bytes (offset + 4)).toNat
      let raw := byteArrayToList (bytes.extract (offset + 8) (offset + 8 + size))
      match Codec.decode (α := Block) raw with
      | some (b, []) => go (offset + 8 + size) (acc.push b)
      | _ => .error s!"record {acc.size} at offset {offset} does not decode"

/-- Replace the first output of a transaction's body with `f` of it. -/
def mapFirstOutput (body : TxBody) (f : TxOut → TxOut) : TxBody :=
  match body.outputs with
  | ⟨o :: os, h⟩ => { body with outputs := ⟨f o :: os, h⟩ }
  | outputs => { body with outputs := outputs }

/-- The coinbase of a block with `f` applied to its first output, the header
unchanged. -/
def mapCoinbaseOutput (b : Block) (f : TxOut → TxOut) : Block :=
  match b.txs with
  | ⟨coinbase :: rest, h⟩ =>
    let body := mapFirstOutput coinbase.body f
    if hne : body.inputs.val ≠ [] then
      { b with txs := ⟨Tx.legacy body hne :: rest, by simpa using h⟩ }
    else b
  | _ => b

/-- The outpoint the first input of the block's second transaction spends:
in block 170, the block-9 coinbase output. -/
def spentOutpoint (b : Block) : Option OutPoint :=
  (b.txs.val[1]?.bind fun tx => tx.body.inputs.val.head?).map (·.prevout)

/-- Flip the low bit of the byte at index 1 of a script, the first byte of
the public key in a pay-to-public-key scriptPubKey. -/
def flipKeyByte (script : Script) : Script :=
  let bytes := script.code.val.mapIdx fun i byte => if i == 1 then byte ^^^ 1 else byte
  if h : bytes.length < 2 ^ 64 then ⟨⟨bytes, h⟩⟩ else script

/-- The state with `f` applied to the coin at `o`. -/
def mapCoin (s : ChainState) (o : OutPoint) (f : Coin → Coin) : ChainState :=
  match s.utxos.lookup o with
  | some coin => { s with utxos := s.utxos.insert o (f coin) }
  | none => s

/-- The mutations at height 170 and the rule each must fail: mutations of the
block that keep its header's proof of work, and mutations of the state the
block is connected onto. -/
def negativeCases (s : ChainState) (b : Block) : List (String × String × ChainState × Block) :=
  let spent := (spentOutpoint b).getD ⟨0, 0⟩
  let coinbaseOutpoint : OutPoint := ⟨(b.txs.val.head?.map Tx.txid).getD 0, 0⟩
  [("changed nonce", "header", s,
      { b with header := { b.header with nonce := b.header.nonce + 1 } }),
    ("changed time, so proof of work fails", "header", s,
      { b with header := { b.header with time := 1231006505 } }),
    ("changed coinbase output, header unchanged", "stateless", s,
      mapCoinbaseOutput b fun o => { o with value := o.value - 1 }),
    ("the set already holds the coinbase's outpoint", "bad-txns-BIP30",
      { s with
          utxos := s.utxos.insert coinbaseOutpoint (Coin.mk ChainParams.genesisOutput ⟨1, true⟩) },
      b),
    ("the spent coin is missing", "inputs", { s with utxos := s.utxos.erase spent }, b),
    ("the spent coin is a coinbase output 99 blocks deep", "inputs",
      mapCoin s spent fun coin => { coin with provenance := ⟨71, true⟩ }, b),
    ("the spent coin pays a different key", "scripts",
      mapCoin s spent fun coin =>
        { coin with output := { coin.output with
            scriptPubKey := flipKeyByte coin.output.scriptPubKey } }, b)]

/-- Connect each mutated state and block and check it fails with its rule;
print one line per case. -/
def checkNegative (s : ChainState) (b : Block) : IO Bool := do
  let mut ok := true
  for (label, expected, state, block) in negativeCases s b do
    match connectBlockVerdict PowParams.mainnet ChainParams.mainnet state block with
    | .error name =>
      if name == expected then
        IO.println s!"  block 170, {label}: rejected by {name}"
      else
        IO.eprintln s!"  block 170, {label}: rejected by {name}, expected {expected}"
        ok := false
    | .ok _ =>
      IO.eprintln s!"  block 170, {label}: ACCEPTED, expected {expected}"
      ok := false
  return ok

/-- The sum of the values of the coins in a set. -/
def setValue (utxos : UtxoSet) : Nat := utxos.totalValue

/-- Fetch the fixture, check its first two blocks against the inline
vectors, fold `connectBlock` over the rest from the genesis state, and run
the negative cases at height 170. -/
def check : IO Bool := do
  let bytes ← Tests.PinnedFixture.fetchPinned fixtureName fixtureUrl fixtureSha256
  let blocks ← match readBlocks bytes with
    | .ok blocks => pure blocks
    | .error message => do
      IO.eprintln s!"mainnet fold: {message}"
      return false
  let some genesis := blocks[0]? | do IO.eprintln "mainnet fold: empty file"; return false
  unless genesis == ChainParams.mainnetGenesis do
    IO.eprintln "mainnet fold: the first block is not the mainnet genesis block"
    return false
  unless (blocks[1]?.map fun b => some (Codec.encode b.header)) ==
      some (hexBytes? block1HeaderHex) do
    IO.eprintln "mainnet fold: block 1's header is not the inline vector"
    return false
  let last := blocks.size - 1
  let start ← IO.monoMsNow
  let mut s := FastChainState.genesis ChainParams.mainnet
  let mut ok := true
  for b in blocks.extract 1 (last + 1) do
    if s.height == 170 then
      ok := (← checkNegative s.toChainState b) && ok
    match fastConnectBlockVerdict PowParams.mainnet ChainParams.mainnet s b with
    | .ok next => s := next
    | .error name =>
      IO.eprintln s!"mainnet fold: block {s.height} rejected by {name}"
      return false
  let elapsed := (← IO.monoMsNow) - start
  let final := s.toChainState
  IO.println s!"mainnet fold: genesis and blocks 1 to {final.height - 1} connected in \
    {elapsed} ms; {final.utxos.entries.card} coins worth {setValue final.utxos} satoshis, \
    chain work {final.work}"
  let genesisOutpoint : OutPoint := ⟨ChainParams.genesisCoinbaseBody.txid, 0⟩
  unless s.coins[genesisOutpoint]? == none do
    IO.eprintln "mainnet fold: the genesis coinbase output is in the coin set"
    ok := false
  -- Every coinbase of these blocks claims exactly the subsidy and the fees,
  -- so the coin set is worth the subsidies of blocks 1 to `last`.
  let expectedValue := last * 5_000_000_000
  unless setValue final.utxos == expectedValue do
    IO.eprintln s!"mainnet fold: coin set value {setValue final.utxos}, expected {expectedValue}"
    ok := false
  return ok

end Tests.MainnetFold
