import Tests.BlockFixtures
import Tests.ScriptSpend.Harness
import BtcLean.Script.Spend.Block
import BtcLean.Consensus.BlockCoreView

/-!
  # The script rule of a block on mainnet block 769436

  `connectBlockScriptsRule ScriptFlagParams.mainnet 769436` on block
  769436 (2022-12-29), hash
  `000000000000000000053cd897636612255175a96bf058614f967a7287120aef`, over
  the coin lists of Core's running view (`UtxoSet.blockSpentCoinsCore?`)
  from a UTXO set holding the coins the block spends; a missing coin leaves
  no coin lists and the block fails.

  Why this block and not the SegWit activation block 481824 that
  `Tests/BlockFixtures.lean` already fetches: block 481824 spends outputs of
  4,441 distinct transactions, and fetching them one by one from
  blockstream.info was refused with HTTP 429 after about 660 requests, so a
  first run of `lake test` (and every CI run, which does not keep
  `Tests/fixtures/`) would depend on an explorer's rate limit. Of its 5,192
  inputs, only 7 carry a witness. Block 769436 has 55 transactions and 91
  inputs spending outputs of 89 transactions, and its inputs cover every
  common spend kind under all of the consensus flags: P2PKH, P2SH (wrapped
  SegWit and others), P2WPKH, P2WSH and P2TR.

  The block and the transactions it spends from are fetched from an esplora
  instance on first run and cached under `Tests/fixtures/` (gitignored),
  like the other fixtures. The block is authenticated as in
  `Tests/BlockFixtures.lean`: its header hashes to the requested hash, and
  its merkle and witness commitments pin every transaction byte to that
  header. Each spent-from transaction is requested by txid, decoded with no
  bytes left over, and its txid recomputed from the decoded transaction must
  be the txid it was requested by. The txid is the one the block's own input
  names, so each coin is the output the block's outpoint names, up to
  double-SHA-256 collisions; the explorer is not trusted for the coins.

  What this does not show. The height is not authenticated: nothing here
  checks that the header is in the best chain or at height 769436. The
  check below that the coinbase scriptSig begins with the BIP34 push of
  769436 is a consistency check on the height written here, not a proof of
  it. The coins are bound to the block's outpoints by txid only; nothing
  here checks that they were unspent before the block. Their provenance is
  not known and is set to height 0, with the coinbase flag taken from the
  spent-from transaction's shape; the script rule does not read it. The
  block passing is evidence that the model agrees with Core on this block,
  which Core accepted; it is not a proof about other blocks.

  Cases:
  * the block passes, and the coin lists computed from the set have one
    coin per input of every non-coinbase transaction;
  * changing the amount of one P2WPKH coin makes the block fail (BIP143
    signatures commit to the amount), and so does changing the amount of one
    P2TR coin (BIP341 signatures commit to every spent amount);
  * changing the public key hash in one P2PKH coin's scriptPubKey makes the
    block fail;
  * removing one coin from the set makes the block fail.

  Fetching and reading files is `IO`, so these checks run in the `tests`
  executable (`lake test`), not as elaboration-time `#guard`s.
-/

namespace Tests.BlockScriptsFixture

open BtcLean BtcLean.Consensus BtcLean.Script
open Tests.GoldenVectors Tests.BlockFixtures Tests.ScriptSpend

/-- The display hash of block 769436. -/
def blockHash : String := "000000000000000000053cd897636612255175a96bf058614f967a7287120aef"

/-- The height the block is checked at. Not authenticated (see the module
header). -/
def blockHeight : Nat := 769436

/-- The hexadecimal display form of a hash: its bytes reversed. -/
def displayHex (h : Hash256) : String :=
  let digit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  String.join (h.bytes.reverse.map fun b =>
    String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)])

/-- Where a spent-from transaction is cached locally, by display txid.
Gitignored. -/
def txPath (txid : String) : System.FilePath :=
  System.FilePath.mk "Tests" / "fixtures" / "txs" / s!"{txid}.bin"

/-- The URL serving a transaction's raw bytes. -/
def txUrl (txid : String) : String :=
  s!"https://blockstream.info/api/tx/{txid}/raw"

/-- Fetch every listed transaction that is not already cached, in one
`curl` run that retries on rate limiting. On failure, remove the files this
run was to create, so that no partial download stays in the cache. -/
def fetchTxs (txids : List String) : IO Unit := do
  let missing ← txids.filterM fun txid => do return !(← (txPath txid).pathExists)
  if missing.isEmpty then
    return
  IO.FS.createDirAll (System.FilePath.mk "Tests" / "fixtures" / "txs")
  IO.println s!"fetching {missing.length} transactions into {txPath "<txid>"}"
  let targets := missing.foldl (fun args txid => args ++ #["--output",
    (txPath txid).toString, txUrl txid]) #[]
  let out ← IO.Process.output {
    cmd := "curl"
    args := #["--silent", "--show-error", "--fail", "--location", "--parallel",
      "--parallel-max", "4", "--retry", "8", "--retry-delay", "5", "--max-time", "120"]
      ++ targets
  }
  unless out.exitCode == 0 do
    for txid in missing do
      if ← (txPath txid).pathExists then
        IO.FS.removeFile (txPath txid)
    throw <| IO.userError s!"could not fetch the spent-from transactions: {out.stderr}"

/-- Read a cached transaction and decode it, requiring that it consume every
byte and that its recomputed txid be the one it was requested by. -/
def loadTx (txid : String) : IO Tx := do
  let bytes ← IO.FS.readBinFile (txPath txid)
  match decodeTxExact (byteArrayToList bytes) with
  | some tx =>
    unless tx.txid == hashOfDisplay txid do
      throw <| IO.userError s!"{txPath txid}: the transaction's txid is {displayHex tx.txid}, \
        not the requested {txid}; delete the file"
    return tx
  | none => throw <| IO.userError s!"{txPath txid}: does not decode as one transaction; \
      delete the file"

/-- The spend kind of a scriptPubKey, by its template. -/
def spendKind (scriptPubKey : List UInt8) : String :=
  let shaped (template : List UInt8) (length : Nat) : Bool :=
    scriptPubKey.take template.length == template && scriptPubKey.length == length
  if shaped [0x76, 0xa9, 0x14] 25 && scriptPubKey.drop 23 == [0x88, 0xac] then "P2PKH"
  else if shaped [0xa9, 0x14] 23 && scriptPubKey.getLast? == some 0x87 then "P2SH"
  else if shaped [0x00, 0x14] 22 then "P2WPKH"
  else if shaped [0x00, 0x20] 34 then "P2WSH"
  else if shaped [0x51, 0x20] 34 then "P2TR"
  else "other"

/-- The spend kind of a coin. -/
def coinKind (coin : Coin) : String := spendKind coin.output.scriptPubKey.code.val

/-- The outpoints the block's non-coinbase transactions spend, in block
order. -/
def blockSpends (block : Block) : List OutPoint :=
  (block.txs.val.filter fun tx => !decide tx.Coinbase).flatMap fun tx => tx.body.spends

/-- The set holding, for every outpoint the block spends whose txid is not
in `own` (the block's own txids), the output it names in the spent-from
transaction with that txid. The spent-from transactions are keyed by the
txid `loadTx` checked them against. -/
def utxosOf (own : List Hash256) (block : Block) (spentFrom : List (Hash256 × Tx)) :
    Except String UtxoSet := do
  (blockSpends block).foldlM (init := (∅ : UtxoSet)) fun utxos o => do
    if own.contains o.txid then
      return utxos
    let some (_, tx) := spentFrom.find? (·.1 == o.txid)
      | throw s!"no spent-from transaction {displayHex o.txid}"
    let some output := tx.body.outputs.val[o.vout.toNat]?
      | throw s!"{displayHex o.txid} has no output {o.vout}"
    return utxos.insert o ⟨output, ⟨0, decide tx.Coinbase⟩⟩

/-- The set with the coin at `o` changed by `f`. -/
def mutateCoin (utxos : UtxoSet) (o : OutPoint) (f : Coin → Coin) : UtxoSet :=
  match utxos.lookup o with
  | some coin => utxos.insert o (f coin)
  | none => utxos

/-- The coin with its amount increased by one satoshi. -/
def bumpAmount (coin : Coin) : Coin :=
  { coin with output := { coin.output with value := coin.output.value + 1 } }

/-- The coin with the third byte from the end of its scriptPubKey flipped:
for P2PKH, the last byte of the public key hash. -/
def flipScriptPubKey (coin : Coin) : Coin :=
  let code := coin.output.scriptPubKey.code
  let target := code.val.length - 3
  let flipped := code.val.zipIdx.map fun (b, i) => if i = target then b ^^^ 0x01 else b
  match Serialize.CountedList.ofList? flipped with
  | some code' => { coin with output := { coin.output with scriptPubKey := ⟨code'⟩ } }
  | none => coin

/-- Whether the coinbase scriptSig begins with the BIP34 push of the
height: the minimal little-endian encoding, here three bytes. -/
def coinbaseCommitsHeight (block : Block) (height : Nat) : Bool :=
  match block.txs.val.head? >>= fun cb => cb.body.inputs.val.head? with
  | some input =>
    input.scriptSig.code.val.take 4 == [3, UInt8.ofNat height, UInt8.ofNat (height >>> 8),
      UInt8.ofNat (height >>> 16)]
  | none => false

/-- The rule's verdict on the block from a set, timed. -/
def verdict (block : Block) (utxos : UtxoSet) : IO (Bool × Nat) := do
  let t0 ← IO.monoNanosNow
  let ok ← IO.lazyPure fun _ =>
    (utxos.blockSpentCoinsCore? blockHeight block.txs.val).any fun spentCoins =>
      (connectBlockScriptsRule ScriptFlagParams.mainnet blockHeight).check (spentCoins, block)
  let t1 ← IO.monoNanosNow
  return (ok, t1 - t0)

/-- Fetch (or reuse) the block and the transactions it spends from, and run
the checks the module header lists. Returns `true` when every one holds. -/
def check : IO Bool := do
  let path ← fetchFixture blockHash
  let bytes ← IO.FS.readBinFile path
  let authentic := blockFixtureChecksOut blockHash bytes fun b =>
    decide b.MerkleChecked && decide b.witnessCommits
  let some (block, _) := Serialize.Codec.decode (α := Block) (byteArrayToList bytes)
    | IO.eprintln s!"block {blockHash}: does not decode"; return false
  unless authentic && coinbaseCommitsHeight block blockHeight do
    IO.eprintln s!"block {blockHash}: not authenticated, or its coinbase does not push \
      height {blockHeight}"
    return false
  let own := block.txs.val.map Tx.txid
  let spentFromIds := ((blockSpends block).map (·.txid)).dedup.filter (!own.contains ·)
  let txids := spentFromIds.map displayHex
  fetchTxs txids
  let spentFrom ← txids.mapM loadTx
  let utxos ← match utxosOf own block (spentFromIds.zip spentFrom) with
    | .ok utxos => pure utxos
    | .error e => IO.eprintln s!"block {blockHash}: {e}"; return false
  let some spentCoins := utxos.blockSpentCoinsCore? blockHeight block.txs.val
    | IO.eprintln s!"block {blockHash}: a coin is missing from the set"; return false
  let coins := spentCoins.flatten
  let kinds := ["P2PKH", "P2SH", "P2WPKH", "P2WSH", "P2TR", "other"].map fun kind =>
    s!"{kind} {(coins.filter (coinKind · == kind)).length}"
  let (passes, ns) ← verdict block utxos
  IO.println s!"block {blockHash} at height {blockHeight}: {block.txs.val.length} transactions, \
    {coins.length} inputs from {txids.length} spent-from transactions ({", ".intercalate kinds}); \
    script rule {if passes then "passes" else "FAILS"} in {ns / 1000000} ms"
  -- Each mutation names the first input whose coin has the given kind.
  let firstOf (kind : String) : Option OutPoint :=
    (blockSpends block).find? fun o => (utxos.lookup o).any (coinKind · == kind)
  let mutations : List (String × Option UtxoSet) :=
    [("P2WPKH amount + 1", (firstOf "P2WPKH").map fun o => mutateCoin utxos o bumpAmount),
     ("P2TR amount + 1", (firstOf "P2TR").map fun o => mutateCoin utxos o bumpAmount),
     ("P2PKH public key hash changed",
       (firstOf "P2PKH").map fun o => mutateCoin utxos o flipScriptPubKey),
     ("one coin removed",
       ((blockSpends block).find? fun o => (utxos.lookup o).isSome).map utxos.erase)]
  let mut rejected := true
  for (name, mutated) in mutations do
    match mutated with
    | some changed =>
      let (ok, ms) ← verdict block changed
      IO.println s!"  {name}: {if ok then "PASSES (expected a failure)" else "fails"} \
        in {ms / 1000000} ms"
      rejected := rejected && !ok
    | none =>
      IO.eprintln s!"  {name}: the block has no such input"
      rejected := false
  return passes && rejected

end Tests.BlockScriptsFixture
