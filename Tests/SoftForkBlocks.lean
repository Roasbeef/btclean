import Tests.BlockFixtures
import Tests.BlockScriptsFixture
import Tests.SoftForkForge
import BtcLean.Consensus.ConnectBlock
import Lean.Data.Json
/-!
  # Real blocks at the soft-fork heights through `connectBlock`

  `connectBlockVerdict PowParams.mainnet ChainParams.mainnet` on real mainnet
  blocks at the heights where a rule switches on or is excepted, and on
  real blocks after DERSIG, CHECKLOCKTIMEVERIFY and CSV that contain a spend
  the new rule decides, each from a chain state built for it. The mainnet
  fold of `Tests/MainnetFold.lean` stops at 14,131, below every one of these
  heights.

  Each block, why it is here, and the mutation that must fail with the
  named rule:

  * 91,722, whose coinbase 91,880 repeats, and 91,812, whose coinbase 91,842
    repeats: the coinbase outpoint already in the set, `bad-txns-BIP30`.
  * 91,842 and 91,880, the BIP30 exceptions (`IsBIP30Repeat`): the
    exception list emptied, `bad-txns-BIP30`.
  * 170,060, the BIP16 script flag exception: the flag exceptions emptied,
    `scripts`.
  * 227,930, the last block before BIP34, and 227,931, the BIP34 activation
    block (`BIP34Hash`): the coinbase outpoint already in the set,
    `bad-txns-BIP30`.
  * 363,725, the BIP66 (DERSIG) activation block, its coinbase alone: the
    coinbase outpoint in the set connects; with a stand-in at 227,931 as
    well, `bad-txns-BIP30`.
  * 388,381, the BIP65 (CHECKLOCKTIMEVERIFY) activation block: one spent
    coin's scriptPubKey changed, `scripts`.
  * 388,383, after DERSIG, one pay-to-public-key-hash spend: its signature
    re-encoded with a zero byte before `r`, the same `(r, s)` in a lax but
    not strict DER encoding, `scripts` with the script error `SIG_DER`.
  * 388,432, after CHECKLOCKTIMEVERIFY, with a spend of
    `<388429> OP_CHECKLOCKTIMEVERIFY OP_DROP <key> OP_CHECKSIG` at lock time
    388,429: the lock time lowered to 388,428, `scripts` with
    `UNSATISFIED_LOCKTIME`.
  * 419,328, the CSV activation block (BIP68, BIP112, BIP113) and a
    retarget: a stand-in for the first header of the period, `header`.
  * 419,464, after CSV, with a version-2 spend under a BIP68 time lock of
    512 seconds of `<0x400001> OP_CHECKSEQUENCEVERIFY`, no signature: the
    sequence lowered, `scripts` with `UNSATISFIED_LOCKTIME`; the sequence
    raised, `bad-txns-nonfinal (BIP68)`; the coin recorded at the block's
    own height, `bad-txns-nonfinal (BIP68)`.
  * 692,261, the Taproot script flag exception: the flag exceptions
    emptied, `scripts`.

  At 227,931 BIP30 is still checked: the block's parent has no ancestor at
  the BIP34 height. At 363,725 the coinbase outpoint in the set is not
  rejected while the real `BIP34Hash` header is at 227,931, since BIP34
  then implies BIP30 (that case must connect); with a stand-in there it is.
  Block 481,824 (SegWit) is not run here; `Tests/BlockScriptsFull.lean` runs
  its scripts.

  ## What isolates DERSIG, CHECKLOCKTIMEVERIFY and CSV

  The activation blocks 363,725, 388,381 and 419,328 only show that a real
  block connects with the new rule on; 363,725 has no transaction but its
  coinbase, so no script runs there. The rules are isolated at 388,383,
  388,432 and 419,464 instead. A mutation that changes a transaction is
  connected under the forged header of `Tests/SoftForkForge.lean` (merkle
  root recomputed, minimum-difficulty bits under `forgedPow`), and each such
  block comes with the forged header over the real transactions, which must
  connect. Each case reports the verdict and the script error of the
  mutated input (`inputError`), and the control moves the rule's activation
  height in `ScriptFlagParams` to the block's height plus one (for DERSIG
  and CHECKLOCKTIMEVERIFY that also lowers the header's minimum version,
  which the real version already meets):

  * DERSIG at 388,383: the padded signature fails `SIG_DER`, and connects
    with DERSIG from 388,384 (the lax parser reads the same `(r, s)` and a
    legacy signature hash does not cover the scriptSig).
  * CHECKLOCKTIMEVERIFY at 388,432: the lowered lock time fails
    `UNSATISFIED_LOCKTIME`. With CLTV from 388,433 it still fails `scripts`,
    with `EVAL_FALSE`: the signature commits to the lock time, so the
    control shows the failure moving from CLTV to the signature, not a
    passing block. No mutation that breaks CLTV keeps that signature valid.
  * BIP112 at 419,464: the sequence lowered from `0x00400001` to
    `0x00400000` fails `UNSATISFIED_LOCKTIME` and passes BIP68 (a lock of
    zero); with CSV from 419,465 it connects (the script has no signature).
  * BIP68 at 419,464: the sequence raised to `0x0040ffff` passes the script
    and fails `bad-txns-nonfinal (BIP68)`; the real block with the coin
    recorded at 419,464 instead of its real 419,462 fails the same rule
    without a forged header. Both connect with CSV from 419,465.
    `ChainParams` has one CSV height for BIP68, BIP112 and the BIP113
    cutoff, so these controls turn all three off.

  ## What runs by default

  Blocks 170,060, 388,381, 388,432, 419,328, 419,464 and 692,261 spend
  outputs of several thousand earlier transactions between them, each
  fetched from a public explorer on first run (about an hour at the
  explorers' rate limits), and CI keeps no fixture cache. They run only with
  `BTCLEAN_FULL_SOFT_FORK_BLOCKS=1 lake test`; the other eight run under
  plain `lake test`. So the CHECKLOCKTIMEVERIFY and CSV cases run only on
  request; the DERSIG case runs by default. All fourteen last passed on
  December 5, 2026, from a filled cache: 344 seconds with the variable set,
  5 seconds for the eight default blocks.

  ## The chain state

  The rules read the previous headers only in windows: the parent (the
  link), the eleven before the block (median time past, the BIP113 cutoff),
  the first header of the difficulty period at a retarget height, the
  header at the BIP34 height (`ancestorHeaders` in the BIP30 schedule), and,
  for a BIP68 time lock, the eleven before the coin's block (the median time
  past of its parent). Each state holds the real headers of those windows
  and the genesis header everywhere else, as `Tests/HeaderChain.lean` does,
  so its length is the block's height. The window headers are fetched by
  walking back `prevBlockHash` from the block and must hash to the link
  (thirteen at 419,464, whose time-locked coin is from 419,462, eleven
  elsewhere); the header at 227,931 must hash to
  `ChainParams.mainnet.bip34Hash`; the first header of the period at
  419,328 is fetched by a pinned hash, and the header rule then checks the
  retarget it implies against the block's bits.

  The coin set holds only the coins the block spends that an earlier block
  created, each read from its spent-from transaction, fetched by txid and
  required to hash to that txid, with that transaction's coinbase flag.
  Every coin whose height a rule reads (`heightRead`: a coinbase coin, for
  maturity, or a coin spent by an input with the sequence's disable bit
  clear in a transaction of version 2 or more, for BIP68) is recorded at the
  height of the block its spent-from transaction confirmed in, read from the
  explorer's status of that transaction (`spentCoinsAtHeights`); every
  other coin is recorded at height 0, which no rule reads. This holds for
  every block here. The heights are not authenticated: a status is not
  hashed into anything the test checks, except that each must lie below the
  block's height and, at 419,464, the time-locked coin's must be 419,462.
  At 91,842 and 91,880 the set also holds the unspent coinbase output that
  block repeats, from 91,812 and 91,722, the case the exception is for.

  What a partial coin set cannot show: that the outpoints the block creates
  were absent from the full set before it. BIP30 and the successor's coins
  are checked only against the coins here. Nor does a passing verdict show
  the spent coins were unspent on the real chain at that height; it shows
  the block's inputs, fees, signature-operation cost, scripts and coinbase
  amount are valid against the coins it names.

  ## Authentication and fetching

  Each block is fetched by its display hash and must decode exactly,
  re-encode byte for byte, hash to the requested hash and satisfy its merkle
  commitment (`blockFixtureChecksOut`); the header rule then requires
  mainnet proof of work at the bits the window implies. Heights below
  227,931 are not committed by the block; their hashes are pinned from an
  explorer, and at 91,842 and 91,880 the pair is `ChainParams.mainnet`'s
  BIP30 list. From 227,931 the passing `bad-cb-height` rule shows the
  coinbase commits the height. The transactions the cases mutate are found
  by index and required to have a pinned txid (`txAt`).

  Everything is fetched on first run into the gitignored `Tests/fixtures/`
  (blocks as `block-<hash>.bin`, headers under `headers/`, spent-from
  transactions under `txs/`, statuses under `status/`), from mempool.space
  and, for whatever it does not serve, blockstream.info, four requests at a
  time with curl's backoff on rate limiting and up to four rounds a minute
  apart; later runs read the cache.

  The CHECKLOCKTIMEVERIFY spend at 388,432 was found by scanning the raw
  blocks from 388,381 for scriptSigs whose last push is a script with
  `OP_CHECKLOCKTIMEVERIFY OP_DROP` after a push. Of the two hits in the
  first fifty blocks, the one at 388,427 sits in a branch its spend does not
  execute; this one is the first whose spend runs the opcode. The CSV spends
  were found by scanning 419,328 to 420,577 for version-2 transactions with
  a relative lock: there are four (at 419,370, 419,462, 419,464 and
  419,529), each spending a pay-to-script-hash output whose redeem script
  ends in `OP_CHECKSEQUENCEVERIFY` with no signature. Block 419,464 is the
  smallest of those blocks and its lock is the only time lock.
-/

namespace Tests.SoftForkBlocks

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow BtcLean.Serialize
open Tests.GoldenVectors Tests.BlockFixtures
open Tests.BlockScriptsFixture (displayHex txPath loadTx blockSpends utxosOf mutateCoin
  flipScriptPubKey)
open Tests.SoftForkForge

/-- The esplora API roots tried in order for each fetch. -/
def sources : List String := ["https://mempool.space/api", "https://blockstream.info/api"]

/-- Run `curl` on a list of (output file, URL path) pairs under one API root,
four transfers at a time, retrying on rate limiting. -/
def curlBatch (base : String) (targets : List (System.FilePath × String)) : IO Unit := do
  let args := targets.foldl (fun args (file, path) =>
    args ++ #["--output", file.toString, base ++ path]) #[]
  discard <| IO.Process.output {
    cmd := "curl"
    args := #["--silent", "--fail", "--location", "--parallel", "--parallel-max", "4",
      "--retry", "3", "--retry-delay", "5", "--max-time", "120"] ++ args
  }

/-- Fetch every (file, path) pair whose file is missing or fails `valid`, from
each source in turn, in up to four rounds a minute apart; a file that fails
`valid` after a source is removed before the next. Throws if any file is
still missing at the end. -/
def fetchAll (targets : List (System.FilePath × String)) (valid : System.FilePath → IO Bool) :
    IO Unit := do
  let missing (ts : List (System.FilePath × String)) := ts.filterM fun (file, _) => do
    if ← file.pathExists then
      if ← valid file then return false
      IO.FS.removeFile file
    return true
  let mut pending ← missing targets
  -- Up to four rounds over the sources, a minute apart, for files a
  -- rate-limited source refused.
  for round in List.range 4 do
    if pending.isEmpty then break
    if round > 0 then IO.sleep 60000
    for base in sources do
      if pending.isEmpty then break
      IO.println s!"fetching {pending.length} files from {base}"
      for (file, _) in pending do
        if let some dir := file.parent then IO.FS.createDirAll dir
      -- Batches of 200 keep the command line short.
      for chunk in (List.range ((pending.length + 199) / 200)).map
          (fun i => (pending.drop (200 * i)).take 200) do
        curlBatch base chunk
      pending ← missing pending
  unless pending.isEmpty do
    throw <| IO.userError s!"could not fetch {pending.length} files, the first \
      {(pending.head?.map (·.2)).getD ""}"

/-- Whether a cached block decodes and hashes to `hash`. -/
def blockValid (hash : String) (file : System.FilePath) : IO Bool := do
  let bytes ← IO.FS.readBinFile file
  return blockFixtureChecksOut hash bytes fun b => decide b.MerkleChecked

/-- Fetch (or reuse) and authenticate the block with display hash `hash`. -/
def loadBlock (hash : String) : IO Block := do
  fetchAll [(fixturePath hash, s!"/block/{hash}/raw")] (blockValid hash)
  let bytes ← IO.FS.readBinFile (fixturePath hash)
  match Codec.decode (α := Block) (byteArrayToList bytes) with
  | some (b, []) => return b
  | _ => throw <| IO.userError s!"block {hash} does not decode"

/-- Where a header is cached, as hexadecimal text, by display hash. -/
def headerPath (hash : String) : System.FilePath :=
  System.FilePath.mk "Tests" / "fixtures" / "headers" / s!"{hash}.hex"

/-- Decode a cached header, requiring exactly 80 bytes. -/
def readHeader (file : System.FilePath) : IO (Option BlockHeader) := do
  let text := (← IO.FS.readFile file).trimAscii.toString
  return match hexBytes? text >>= Codec.decode (α := BlockHeader) with
    | some (h, []) => some h
    | _ => none

/-- Fetch (or reuse) the header with display hash `hash`, requiring that it
hash to it. -/
def loadHeader (hash : String) : IO BlockHeader := do
  let valid (file : System.FilePath) : IO Bool := do
    return (← readHeader file).any (·.hash == hashOfDisplay hash)
  fetchAll [(headerPath hash, s!"/block/{hash}/header")] valid
  match ← readHeader (headerPath hash) with
  | some h => return h
  | none => throw <| IO.userError s!"header {hash} does not decode"

/-- The `count` headers before `header`, parent first, each fetched by the
previous one's `prevBlockHash` and so linked by hash. -/
def walkBack (header : BlockHeader) : Nat → IO (List BlockHeader)
  | 0 => return []
  | count + 1 => do
    let parent ← loadHeader (displayHex header.prevBlockHash)
    return parent :: (← walkBack parent count)

/-- The previous headers of a block at `height`, tip-first: the header of
`real` at each height it lists, the genesis header elsewhere. -/
def previousHeaders (height : Nat) (real : List (Nat × BlockHeader)) : List BlockHeader :=
  (List.range height).reverse.map fun k => (real.lookup k).getD ChainParams.mainnet.genesis.header

/-- The state for a block at `height`: the eleven headers before it, the
extra real headers `extra`, and the coin set `utxos`. -/
def stateFor (height : Nat) (block : Block) (extra : List (Nat × BlockHeader)) (utxos : UtxoSet) :
    IO ChainState := do
  let window ← walkBack block.header 11
  let real := (window.zipIdx.map fun (h, i) => (height - 1 - i, h)) ++ extra
  return ⟨previousHeaders height real, utxos⟩

/-- The state for a block at `height` as `stateFor`, with the `depth` real
headers before the block instead of eleven. -/
def stateForDepth (height : Nat) (block : Block) (depth : Nat) (extra : List (Nat × BlockHeader))
    (utxos : UtxoSet) : IO ChainState := do
  let window ← walkBack block.header depth
  let real := (window.zipIdx.map fun (h, i) => (height - 1 - i, h)) ++ extra
  return ⟨previousHeaders height real, utxos⟩

/-- Fetch (or reuse) the transactions with the listed display txids. Each
must decode and hash to its txid. -/
def fetchTxs (txids : List String) : IO Unit :=
  fetchAll (txids.map fun txid => (txPath txid, s!"/tx/{txid}/raw")) fun file => do
    let txid := (file.fileStem.getD "")
    try
      discard <| loadTx txid
      return true
    catch _ =>
      return false

/-- The set of the coins the block spends from earlier blocks. -/
def spentCoins (block : Block) : IO UtxoSet := do
  let own := block.txs.val.map Tx.txid
  let spentFromIds := ((blockSpends block).map (·.txid)).dedup.filter (!own.contains ·)
  let txids := spentFromIds.map displayHex
  fetchTxs txids
  let spentFrom ← txids.mapM loadTx
  match utxosOf own block (spentFromIds.zip spentFrom) with
  | .ok utxos => return utxos
  | .error e => throw <| IO.userError e

/-- Where a transaction's confirmation status (an esplora `/tx/<txid>/status`
object) is cached, by display txid. -/
def statusPath (txid : String) : System.FilePath :=
  System.FilePath.mk "Tests" / "fixtures" / "status" / s!"{txid}.json"

/-- The `block_height` of a cached status object, if it parses and has one. -/
def readStatusHeight (file : System.FilePath) : IO (Option Nat) := do
  let text ← IO.FS.readFile file
  return match Lean.Json.parse text with
    | .ok json => (json.getObjValAs? Nat "block_height").toOption
    | .error _ => none

/-- The outpoints whose coin heights a rule reads when the block is
connected: those of coinbase coins in `utxos` (maturity, `inputs`), and those
spent by an input with the sequence's disable bit clear in a transaction of
version 2 or more (BIP68). No other rule reads a coin's height. -/
def heightRead (block : Block) (utxos : UtxoSet) : List OutPoint :=
  let locked := (block.txs.val.filter fun tx => !decide tx.Coinbase &&
      decide (2 ≤ tx.body.version.toNat)).flatMap fun tx =>
    (tx.body.inputs.val.filter (·.sequence &&& sequenceLockTimeDisableFlag == 0)).map
      (·.prevout)
  (blockSpends block).filter fun o =>
    locked.contains o || ((utxos.lookup o).map (·.provenance.coinbase)).getD false

/-- The set of `spentCoins`, with each coin whose height a rule reads
(`heightRead`) recorded at the height of the block its spent-from
transaction confirmed in, read from the explorer's status of that
transaction; every such height must be below `height`. The other coins stay
at height 0, which no rule reads. -/
def spentCoinsAtHeights (height : Nat) (block : Block) : IO UtxoSet := do
  let utxos ← spentCoins block
  let ids := ((heightRead block utxos).map (·.txid)).dedup
  fetchAll (ids.map fun id => (statusPath (displayHex id), s!"/tx/{displayHex id}/status"))
    fun file => return (← readStatusHeight file).isSome
  let heights ← ids.mapM fun id => do
    let some h ← readStatusHeight (statusPath (displayHex id))
      | throw <| IO.userError s!"no height for {displayHex id}"
    unless h < height do
      throw <| IO.userError s!"{displayHex id} confirmed at {h}, not below {height}"
    return (id, h)
  return (heightRead block utxos).foldl (init := utxos) fun acc o =>
    match acc.lookup o, heights.lookup o.txid with
    | some coin, some h =>
      acc.insert o { coin with provenance := { coin.provenance with height := h } }
    | _, _ => acc

/-- The first output of a block's coinbase as a coin at its outpoint. -/
def coinbaseCoin (block : Block) (height : Nat) : Option (OutPoint × Coin) := do
  let coinbase ← block.txs.val.head?
  let output ← coinbase.body.outputs.val.head?
  return (⟨coinbase.txid, 0⟩, ⟨output, ⟨height, true⟩⟩)

/-- The set with the block's own first coinbase output already in it. -/
def withCoinbaseCoin (utxos : UtxoSet) (block : Block) (height : Nat) : UtxoSet :=
  match coinbaseCoin block height with
  | some (o, coin) => utxos.insert o coin
  | none => utxos

/-- Mainnet with the script flag exceptions removed. -/
def withoutFlagExceptions : ChainParams :=
  { ChainParams.mainnet with
    scriptFlags := { ScriptFlagParams.mainnet with exceptions := [] } }

/-- Mainnet with the BIP30 exceptions removed. -/
def withoutBip30Repeats : ChainParams :=
  { ChainParams.mainnet with bip30Repeats := [] }

/-- The verdict's text: `connects` or the failed rule. -/
def verdictText : Except String ChainState → String
  | .ok _ => "connects"
  | .error rule => rule

/-- Connect `block` onto `state` under mainnet, which must succeed, then run
each case (description, parameters, state, expected verdict text) and
compare. Returns `true` when every verdict is the expected one. -/
def runCase (height : Nat) (block : Block) (state : ChainState)
    (cases : List (String × ChainParams × ChainState × String)) : IO Bool := do
  let t0 ← IO.monoMsNow
  let verdict := connectBlockVerdict PowParams.mainnet ChainParams.mainnet state block
  let text ← IO.lazyPure fun _ => verdictText verdict
  let t1 ← IO.monoMsNow
  let inputs := (blockSpends block).length
  IO.println s!"block {height}: {block.txs.val.length} transactions, {inputs} inputs, \
    {state.utxos.keys.card} coins in the set: {text} ({t1 - t0} ms)"
  let mut ok := text == "connects"
  for (name, params, mutated, expected) in cases do
    let got ← IO.lazyPure fun _ => verdictText (connectBlockVerdict PowParams.mainnet params
      mutated block)
    let pass := got == expected
    IO.println s!"  {name}: {got}{if pass then "" else s!" (expected {expected})"}"
    ok := ok && pass
  return ok

/-- A case whose block fails to load or whose state cannot be built reports
the error and fails. -/
def guarded (height : Nat) (run : IO Bool) : IO Bool := do
  try run catch e =>
    IO.eprintln s!"block {height}: {e}"
    return false

/-- The coinbase-outpoint case shared by the blocks where BIP30 is checked. -/
def coinbaseOutpointCase (height : Nat) (block : Block) (state : ChainState) :
    String × ChainParams × ChainState × String :=
  ("the coinbase outpoint already in the set", ChainParams.mainnet,
    { state with utxos := withCoinbaseCoin state.utxos block height }, "bad-txns-BIP30")

/-- The header at the BIP34 height, authenticated by `bip34Hash`. -/
def bip34Header : IO (Nat × BlockHeader) := do
  let p := ChainParams.mainnet
  return (p.bip34Height, ← loadHeader (displayHex p.bip34Hash))

/-- A block where BIP30 is checked, with the coinbase-outpoint mutation. -/
def bip30Checked (height : Nat) (hash : String) : IO Bool := guarded height do
  let block ← loadBlock hash
  let state ← stateFor height block [] (← spentCoinsAtHeights height block)
  runCase height block state [coinbaseOutpointCase height block state]

/-- A BIP30 exception block, connected with the unspent coinbase output it
repeats (from block `earlier` at `earlierHeight`) in the set; with the
exception list emptied it fails BIP30. -/
def bip30Repeat (height : Nat) (hash : String) (earlierHeight : Nat) (earlierHash : String) :
    IO Bool := guarded height do
  let block ← loadBlock hash
  let earlier ← loadBlock earlierHash
  let some (o, coin) := coinbaseCoin earlier earlierHeight
    | throw <| IO.userError "no coinbase"
  unless (coinbaseCoin block height).map (·.1) == some o do
    throw <| IO.userError s!"the coinbase does not repeat block {earlierHeight}'s"
  let state ← stateFor height block [] ((← spentCoinsAtHeights height block).insert o coin)
  runCase height block state
    [("the BIP30 exception list emptied", withoutBip30Repeats, state, "bad-txns-BIP30")]

/-- A script flag exception block; with the exceptions emptied it fails
`scripts`. -/
def flagException (height : Nat) (hash : String) (afterBip34 : Bool) : IO Bool :=
    guarded height do
  let block ← loadBlock hash
  let extra ← if afterBip34 then bip34Header.map ([·]) else pure []
  let state ← stateFor height block extra (← spentCoinsAtHeights height block)
  runCase height block state
    [("the script flag exceptions emptied", withoutFlagExceptions, state, "scripts")]

/-- Block 363,725, its coinbase alone: with its coinbase outpoint in the set
it still connects, BIP30 being implied by BIP34 on this chain, and with a
stand-in for the header at 227,931 it fails BIP30. -/
def block363725 : IO Bool := guarded 363725 do
  let block ← loadBlock "00000000000000000379eaa19dce8c9b722d46ae6a57c2f1a988119488b50931"
  let bip34 ← bip34Header
  let state ← stateFor 363725 block [bip34] (← spentCoinsAtHeights 363725 block)
  let withCoin := { state with utxos := withCoinbaseCoin state.utxos block 363725 }
  let standIn ← stateFor 363725 block [] withCoin.utxos
  runCase 363725 block state
    [("the coinbase outpoint already in the set", ChainParams.mainnet, withCoin, "connects"),
     ("that, and a stand-in for the header at 227,931", ChainParams.mainnet, standIn,
       "bad-txns-BIP30")]

/-- Block 388,381; with one spent coin's scriptPubKey changed it fails
`scripts`. -/
def block388381 : IO Bool := guarded 388381 do
  let block ← loadBlock "000000000000000004c2b624ed5d7756c508d90fd0da2c7c679febfa6c4735f0"
  let state ← stateFor 388381 block [← bip34Header]
    (← spentCoinsAtHeights 388381 block)
  let some o := (blockSpends block).find? fun o => (state.utxos.lookup o).isSome
    | throw <| IO.userError "no spent coin"
  runCase 388381 block state
    [("one spent coin's scriptPubKey changed", ChainParams.mainnet,
      { state with utxos := mutateCoin state.utxos o flipScriptPubKey }, "scripts")]

/-- Block 419,328, at a retarget; with a stand-in for the first header of the
period (417,312) it fails `header`. -/
def block419328 : IO Bool := guarded 419328 do
  let block ← loadBlock "000000000000000004a1b34462cb8aeebd5799177f7a29cf28f2d1961716b5b5"
  let first ← loadHeader "0000000000000000047b023f02222a66865484f6e990af65061f0b3cc1ed319f"
  let bip34 ← bip34Header
  let utxos ← spentCoinsAtHeights 419328 block
  let state ← stateFor 419328 block [bip34, (417312, first)] utxos
  let standIn ← stateFor 419328 block [bip34] utxos
  runCase 419328 block state
    [("a stand-in for the period's first header", ChainParams.mainnet, standIn, "header")]

/-- Connect each forged case (description, parameters, block, expected
verdict text, expected `inputError` of input `input` of transaction
`txIndex`) onto `state` under `forgedPow`, and compare both. Returns `true`
when every result is the expected one. -/
def runForged (height : Nat) (state : ChainState) (txIndex input : Nat)
    (cases : List (String × ChainParams × Block × String × String)) : IO Bool := do
  let mut ok := true
  for (name, params, block, expected, expectedError) in cases do
    let got ← IO.lazyPure fun _ => verdictText (connectBlockVerdict forgedPow params state block)
    let error := inputError params height block state.utxos txIndex input
    let pass := got == expected && error == expectedError
    IO.println s!"  {name}: {got}; transaction {txIndex} input {input}: {error}\
      {if pass then "" else s!" (expected {expected}; {expectedError})"}"
    ok := ok && pass
  return ok

/-- The forged control and the forged mutation of transaction `txIndex` by
`f`, both on `parent`. -/
def forgePair (block : Block) (parent : BlockHeader) (txIndex : Nat) (f : Tx → Option Tx) :
    IO (Block × Block) := do
  let some control := forge block parent block.txs.val
    | throw <| IO.userError "the control header cannot be forged"
  let some mutated := replaceTx block txIndex f >>= forge block parent
    | throw <| IO.userError s!"transaction {txIndex} cannot be mutated"
  return (control, mutated)

/-- Mainnet with a script flag's activation height moved by `f`. -/
def withScriptFlags (f : ScriptFlagParams → ScriptFlagParams) : ChainParams :=
  { ChainParams.mainnet with scriptFlags := f ScriptFlagParams.mainnet }

/-- Block 388,383 (DERSIG active), whose one transaction but the coinbase
spends a pay-to-public-key-hash output. It connects with its coin at its real
height. With the signature padded by `paddedSignature` under a forged header
it fails `scripts` with `SIG_DER`, and connects with DERSIG moved to the
next height; the forged header over the real transactions connects. -/
def block388383 : IO Bool := guarded 388383 do
  let block ← loadBlock "00000000000000000d52bf2b4d8d87cfa4dfac77d96f282c89a09ef285e8dfef"
  let state ← stateFor 388383 block [← bip34Header] (← spentCoinsAtHeights 388383 block)
  let some parent := state.headers.head? | throw <| IO.userError "no parent"
  let (control, mutated) ← forgePair block parent 1 (withPaddedSignature 0)
  let noDerSig := withScriptFlags ({ · with derSigHeight := 388384 })
  let real ← runCase 388383 block state []
  let forged ← runForged 388383 state 1 0
    [("the header forged, the transactions real", ChainParams.mainnet, control, "connects", "OK"),
     ("the signature padded before r", ChainParams.mainnet, mutated, "scripts", "SIG_DER"),
     ("that, with DERSIG from 388,384", noDerSig, mutated, "connects", "OK")]
  return real && forged

/-- Transaction `index` of the block, required to have display txid
`txid`. -/
def txAt (block : Block) (index : Nat) (txid : String) : IO Tx := do
  let some tx := block.txs.val[index]? | throw <| IO.userError s!"no transaction {index}"
  unless tx.txid == hashOfDisplay txid do
    throw <| IO.userError s!"transaction {index} is not {txid}"
  return tx

/-- Block 388,432 (CHECKLOCKTIMEVERIFY active). Its transaction 564,
`7eac45ad…2fedf3`, spends a pay-to-script-hash output whose redeem script is
`<388429> OP_CHECKLOCKTIMEVERIFY OP_DROP <key> OP_CHECKSIG`, with lock time
388,429 and sequence 0. With the lock time lowered to 388,428 under a forged
header it fails `scripts` with `UNSATISFIED_LOCKTIME`. With CLTV moved to
the next height the lowered lock time still fails `scripts`, now with
`EVAL_FALSE`: the signature covers the lock time, so no mutation that breaks
CLTV leaves the signature valid. -/
def block388432 : IO Bool := guarded 388432 do
  let block ← loadBlock "00000000000000000c5ac793595eecd8b550f30787fa9e13c7189d0570e3db4a"
  discard <| txAt block 564 "7eac45ade99281c1458aca234f2ea260fee9075065d260b0d3118df8bd2fedf3"
  let state ← stateFor 388432 block [← bip34Header] (← spentCoinsAtHeights 388432 block)
  let some parent := state.headers.head? | throw <| IO.userError "no parent"
  let (control, mutated) ← forgePair block parent 564 (withLockTime 388428)
  let noCltv := withScriptFlags ({ · with checkLockTimeVerifyHeight := 388433 })
  let real ← runCase 388432 block state []
  let forged ← runForged 388432 state 564 0
    [("the header forged, the transactions real", ChainParams.mainnet, control, "connects", "OK"),
     ("the lock time lowered to 388,428", ChainParams.mainnet, mutated, "scripts",
       "UNSATISFIED_LOCKTIME"),
     ("that, with CLTV from 388,433", noCltv, mutated, "scripts", "EVAL_FALSE")]
  return real && forged

/-- Block 419,464 (CSV active). Its transaction 1, `233b6159…36d389`, of
version 2, spends with sequence `0x00400001` (a BIP68 time lock of 512
seconds) a pay-to-script-hash output of transaction `caf06aea…cf3174`,
confirmed at 419,462, whose redeem script is `<0x400001>
OP_CHECKSEQUENCEVERIFY`, with no signature. The coin is at its real height
and the state holds the thirteen real headers before the block, so the
BIP68 lock is computed from the median time past of 419,461. With the coin
recorded at the block's own height the lock reaches the parent's median
time past and the block fails BIP68. Under a forged header, the sequence
lowered to `0x00400000` fails `scripts` with `UNSATISFIED_LOCKTIME` and
passes BIP68; raised to `0x0040ffff` it passes the script and fails BIP68.
With CSV moved to the next height, which turns off BIP68 and BIP112 here,
each mutation connects. -/
def block419464 : IO Bool := guarded 419464 do
  let block ← loadBlock "000000000000000001c89d03bea21d874cb6e0aab791fdd6436596618d9cfb6c"
  let tx ← txAt block 1 "233b6159c181c9c7ebee9240035bbfe26004345afe97b59d203ae3f1de36d389"
  let some spent := tx.body.inputs.val.head?.map (·.prevout) | throw <| IO.userError "no input"
  let utxos ← spentCoinsAtHeights 419464 block
  unless ((utxos.lookup spent).map (·.provenance.height)) == some 419462 do
    throw <| IO.userError "the CSV coin is not at 419,462"
  let state ← stateForDepth 419464 block 13 [← bip34Header] utxos
  let some parent := state.headers.head? | throw <| IO.userError "no parent"
  let atBlock := { state with utxos := mutateCoin utxos spent fun coin =>
    { coin with provenance := { coin.provenance with height := 419464 } } }
  let noCsv := withScriptFlags ({ · with checkSequenceVerifyHeight := 419465 })
  let (control, lowered) ← forgePair block parent 1 (withSequence 0 0x00400000)
  let (_, raised) ← forgePair block parent 1 (withSequence 0 0x0040ffff)
  let real ← runCase 419464 block state
    [("the CSV coin recorded at 419,464", ChainParams.mainnet, atBlock,
       "bad-txns-nonfinal (BIP68)"),
     ("that, with CSV from 419,465", noCsv, atBlock, "connects")]
  let forged ← runForged 419464 state 1 0
    [("the header forged, the transactions real", ChainParams.mainnet, control, "connects", "OK"),
     ("the sequence lowered to 0x00400000", ChainParams.mainnet, lowered, "scripts",
       "UNSATISFIED_LOCKTIME"),
     ("that, with CSV from 419,465", noCsv, lowered, "connects", "OK"),
     ("the sequence raised to 0x0040ffff", ChainParams.mainnet, raised,
       "bad-txns-nonfinal (BIP68)", "OK"),
     ("that, with CSV from 419,465", noCsv, raised, "connects", "OK")]
  return real && forged

/-- The environment variable that adds the four blocks with thousands of
spent-from transactions to the run. -/
def envVar : String := "BTCLEAN_FULL_SOFT_FORK_BLOCKS"

/-- Run the blocks; returns `true` when all connect and every mutation fails
with its rule. Blocks 170,060, 388,381, 388,432, 419,328, 419,464 and
692,261 run only when `BTCLEAN_FULL_SOFT_FORK_BLOCKS` is set. -/
def check : IO Bool := do
  let p := ChainParams.mainnet
  let hash91842 := displayHex ((p.bip30Repeats.lookup 91842).getD 0)
  let hash91880 := displayHex ((p.bip30Repeats.lookup 91880).getD 0)
  let hash91722 := "00000000000271a2dc26e7667f8419f2e15416dc6955e5a6c6cdf3f2574dd08e"
  let hash91812 := "00000000000af0aed4792b1acee3d966af36cf5def14935db8de83d6f9306f2f"
  let flagHashes := p.scriptFlags.exceptions.map (displayHex ·.1)
  let full := (← IO.getEnv envVar).isSome
  let small := [
    bip30Checked 91722 hash91722,
    bip30Checked 91812 hash91812,
    bip30Repeat 91842 hash91842 91812 hash91812,
    bip30Repeat 91880 hash91880 91722 hash91722,
    bip30Checked 227930 "0000000000000251b3834c8d5b9c041bfaa0fedb93c0f16099d0072ed6b629d6",
    bip30Checked 227931 (displayHex p.bip34Hash),
    block363725,
    block388383]
  let large := [
    flagException 170060 (flagHashes.getD 0 "") false,
    block388381,
    block388432,
    block419328,
    block419464,
    flagException 692261 (flagHashes.getD 1 "") true]
  let t0 ← IO.monoMsNow
  let results ← (if full then small ++ large else small).mapM id
  let t1 ← IO.monoMsNow
  let ok := results.all id
  IO.println s!"soft-fork blocks: {results.count true} of {results.length} pass ({t1 - t0} ms)"
  unless full do
    IO.println s!"soft-fork blocks: 170,060, 388,381, 388,432, 419,328, 419,464 and 692,261 \
      skipped; set {envVar} to run them"
  return ok

end Tests.SoftForkBlocks
