import Tests.BlockScriptsFixture
import Tests.PinnedFixture

/-!
  # The script rule of the whole SegWit activation block, 481824

  `connectBlockScriptsRule ScriptFlagParams.mainnet 481824`, over the coin lists
  `UtxoSet.blockSpentCoinsCore?` computes from Core's running view, on block
  481824 (2017-08-24), hash
  `0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893`, with a
  UTXO set holding the coins the block spends: every one of its 5,192
  inputs, spending outputs of 4,150 distinct earlier transactions. (The
  block has 4,441 distinct input transaction ids when its own transactions
  are counted; spends of an output created in the same block are not
  looked up in the set.) `Tests/BlockScriptsFixture.lean` does the same for
  the 91 inputs of block 769436 under `lake test`; this block is too costly
  to fetch for every run, so the check is a documented manual run, like the four
  large blocks of `Tests/SoftForkBlocks.lean`.

  Measured on 2026-12-05 (compiled, one machine, the rest of the machine
  busy): over the coin lists of Core's running view the block passes in 32
  seconds; the P2PKH mutation fails in 266 ms and the removed coin in 3 ms.
  (An earlier run over the coin-set form `blockSpentCoins?` took 646
  seconds, but it predates the compiled fast paths for secp256k1 scalar
  multiplication and field inversion, which account for most of the
  difference.) The block has 4,673 P2PKH, 518 P2SH and 1 P2WPKH input,
  no P2WSH or P2TR. The amount mutation finds no P2WPKH coin in the fetched
  set, so it is reported as not applicable: the one P2WPKH input spends an
  output created in the block itself, which the running view supplies and
  the set does not hold (`Tests/Block481824Connect.lean` mutates that input
  through the block). Fetching 4,150
  transactions took about 2.5 hours; the bundle is 11,673,746 bytes.

  Run it with `BTCLEAN_FULL_BLOCK_481824=1 lake test`. Without the variable,
  `check` prints that it was skipped and passes. The spent-from transactions
  come from one bundle file, `Tests/fixtures/block-481824-prevouts.bundle`
  (gitignored, never committed): a CompactSize count followed by that many
  raw transactions (the project's `CountedList Tx` codec), in order of first
  use by the block's inputs. `scripts/fetch_block_481824_prevouts.py` builds
  it from several public explorers at a polite rate and with back-off. The
  bundle's SHA-256 is pinned below, so a changed bundle is refused. That
  pin guards against a stale or damaged file; it is not what authenticates
  the coins.

  The coins are authenticated by the Lean test itself, as in
  `Tests/BlockScriptsFixture.lean`. The block is authenticated as in
  `Tests/BlockFixtures.lean`: its header hashes to the requested hash, and
  its merkle and witness commitments pin every transaction byte to that
  header. Each bundled transaction is decoded by the codec, the bundle must
  decode with no bytes left over, and the txid recomputed from each decoded
  transaction is the key it is looked up by. A coin is the output of the
  transaction whose recomputed txid equals the one the block's input names,
  so the explorers are not trusted, up to double-SHA-256 collisions.

  What this does not show. The height is not authenticated: the check that
  the coinbase scriptSig begins with the BIP34 push of 481824 is a
  consistency check on the height written here, not a proof of it. Nothing
  checks that the coins were unspent before the block. Their provenance is
  not known and is set to height 0, with the coinbase flag taken from the
  spent-from transaction's shape; the script rule does not read it. One
  block, which Core accepted, passing is evidence that the model agrees with
  Core on it, not a proof about other blocks.

  Cases:
  * the block passes;
  * changing the public key hash in one P2PKH coin's scriptPubKey makes it
    fail;
  * removing one coin from the set makes it fail;
  * changing the amount of one P2WPKH coin, when the block has one, makes it
    fail (BIP143 signatures commit to the amount).
-/

namespace Tests.BlockScriptsFull

open BtcLean BtcLean.Consensus BtcLean.Script
open Tests.GoldenVectors Tests.BlockFixtures Tests.ScriptSpend Tests.BlockScriptsFixture
open Tests.PinnedFixture

/-- The display hash of block 481824. -/
def blockHash : String := "0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893"

/-- The height the block is checked at. Not authenticated (see the module
header). -/
def height : Nat := 481824

/-- The environment variable that turns the run on. -/
def envVar : String := "BTCLEAN_FULL_BLOCK_481824"

/-- Where the bundle of spent-from transactions is cached. Gitignored. -/
def bundlePath : System.FilePath :=
  System.FilePath.mk "Tests" / "fixtures" / "block-481824-prevouts.bundle"

/-- The SHA-256 of the bundle built by `scripts/fetch_block_481824_prevouts.py`
from this block. -/
def bundleSha256 : String := "fe38768bae6be0a0b9ed5f2375dc9ac283e7259455a2761cba25e74c87fc11f0"

/-- The script rule's verdict on the block from a set, over the coin lists of
Core's running view (`UtxoSet.blockSpentCoinsCore?`, the form `BlockConnects`
reads): `false` when those lists do not exist, as when a coin is missing.
Timed. -/
def verdictAt (block : Block) (utxos : UtxoSet) : IO (Bool × Nat) := do
  let t0 ← IO.monoNanosNow
  let ok ← IO.lazyPure fun _ =>
    match utxos.blockSpentCoinsCore? height block.txs.val with
    | some coins => (connectBlockScriptsRule ScriptFlagParams.mainnet height).check (coins, block)
    | none => false
  let t1 ← IO.monoNanosNow
  return (ok, t1 - t0)

/-- Read the bundle, refusing a file whose SHA-256 is not the pinned one, and
decode it with no bytes left over. -/
def loadBundle : IO (List Tx) := do
  unless ← bundlePath.pathExists do
    throw <| IO.userError s!"{bundlePath} is missing; run \
      `python3 scripts/fetch_block_481824_prevouts.py` to build it"
  let bytes ← IO.FS.readBinFile bundlePath
  let actual := sha256Hex bytes
  unless actual == bundleSha256 do
    throw <| IO.userError s!"{bundlePath}: sha256 {actual} is not the pinned {bundleSha256}"
  match Serialize.Codec.decode (α := Serialize.CountedList Tx) (byteArrayToList bytes) with
  | some (txs, []) => return txs.val
  | _ => throw <| IO.userError s!"{bundlePath}: does not decode as a counted list of transactions \
      with no bytes left over"

/-- Run the checks the module header lists, when `BTCLEAN_FULL_BLOCK_481824`
is set. Returns `true` when they all hold, or when the run is skipped. -/
def check : IO Bool := do
  unless (← IO.getEnv envVar).isSome do
    IO.println s!"block {blockHash}: whole-block script rule skipped (set {envVar}=1 to run)"
    return true
  let bytes ← IO.FS.readBinFile (← fetchFixture blockHash)
  let authentic := blockFixtureChecksOut blockHash bytes fun b =>
    decide b.MerkleChecked && decide b.witnessCommits
  let some (block, _) := Serialize.Codec.decode (α := Block) (byteArrayToList bytes)
    | IO.eprintln s!"block {blockHash}: does not decode"; return false
  unless authentic && coinbaseCommitsHeight block height do
    IO.eprintln s!"block {blockHash}: not authenticated, or its coinbase does not push \
      height {height}"
    return false
  let own := block.txs.val.map Tx.txid
  let bundled ← loadBundle
  -- The key of each transaction is the txid recomputed from its decoded bytes.
  let spentFrom := bundled.map fun tx => (tx.txid, tx)
  let utxos ← match utxosOf own block spentFrom with
    | .ok utxos => pure utxos
    | .error e => IO.eprintln s!"block {blockHash}: {e}"; return false
  let some spentCoins := utxos.blockSpentCoinsCore? height block.txs.val
    | IO.eprintln s!"block {blockHash}: a coin is missing from the set"; return false
  let coins := spentCoins.flatten
  let kinds := ["P2PKH", "P2SH", "P2WPKH", "P2WSH", "P2TR", "other"].map fun kind =>
    s!"{kind} {(coins.filter (coinKind · == kind)).length}"
  let (passes, ns) ← verdictAt block utxos
  IO.println s!"block {blockHash} at height {height}: {block.txs.val.length} transactions, \
    {coins.length} inputs from {bundled.length} bundled transactions \
    ({", ".intercalate kinds}); script rule {if passes then "passes" else "FAILS"} \
    in {ns / 1000000} ms"
  let firstOf (kind : String) : Option OutPoint :=
    (blockSpends block).find? fun o => (utxos.lookup o).any (coinKind · == kind)
  let mutations : List (String × Bool × Option UtxoSet) :=
    [("P2PKH public key hash changed", true,
       (firstOf "P2PKH").map fun o => mutateCoin utxos o flipScriptPubKey),
     ("one coin removed", true,
       ((blockSpends block).find? fun o => (utxos.lookup o).isSome).map utxos.erase),
     ("P2WPKH amount + 1", false,
       (firstOf "P2WPKH").map fun o => mutateCoin utxos o bumpAmount)]
  let mut rejected := true
  for (name, required, mutated) in mutations do
    match mutated with
    | some changed =>
      let (ok, ms) ← verdictAt block changed
      IO.println s!"  {name}: {if ok then "PASSES (expected a failure)" else "fails"} \
        in {ms / 1000000} ms"
      rejected := rejected && !ok
    | none =>
      IO.println s!"  {name}: the block has no such input"
      rejected := rejected && !required
  return passes && rejected

end Tests.BlockScriptsFull
