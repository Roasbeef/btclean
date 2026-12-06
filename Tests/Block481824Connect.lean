import Tests.SoftForkBlocks
import Tests.BlockScriptsFull
import BtcLean.Consensus.ConnectBlockFast

/-!
  # Block 481,824, the first SegWit block, through `connectBlockVerdict`

  `connectBlockVerdict PowParams.mainnet ChainParams.mainnet` on the real
  block 481,824 (2017-08-24), hash
  `0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893`, with
  5,192 inputs, from a chain state built for height 481,824. Until this test
  the block's scripts ran through `connectBlockScriptsRule` alone
  (`Tests/BlockScriptsFull.lean`) and its block-level rules ran one at a time
  (`Tests/BlockFixtures.lean`); no run went through the composed rule.

  The run uses `fastConnectBlockVerdict`, whose verdict equals
  `connectBlockVerdict`'s on the abstraction of the state
  (`fastConnectBlockVerdict_toChainState`), over the hash-map coin set
  `CoinMap`.

  Cases:
  * the real block connects, and the successor state has the next height,
    none of the spent coins, and the block's first coinbase output;
  * a changed header nonce fails `header` (proof of work);
  * a changed byte of the last transaction fails `stateless`, with the
    merkle root no longer committing to the transactions (the txid tree);
  * a changed witness byte of one SegWit transaction fails `stateless`, with
    the merkle root still committing and the witness commitment not
    (`Block.MerkleChecked` holds, `Block.witnessCommits` does not);
  * the coinbase's first output raised by one satoshi, with the merkle root
    recomputed, fails `bad-cb-amount`;
  * the public key of the witness of the transaction that spends a native
    P2WPKH output changed, with the witness commitment and merkle root
    recomputed, fails `scripts`;
  * one spent coin of a SegWit transaction with its amount raised by one
    satoshi (the BIP143 signature commits to the amount) fails `scripts`;
  * one spent coin removed from the set fails `inputs`;
  * the first input of the second plain transaction replaced by the first
    input of the first (an input spent twice), with the witness commitment
    and merkle root recomputed, fails `inputs`.

  The "recomputed" mutations cannot keep the header's proof of work, so they
  run the rules of `blockConnectsRules` in order but skip the `header` rule;
  the verdict is the first of the other rules to fail. Before the
  commitments are recomputed the helper is checked to be the identity on the
  real block (`rederive block = some block`), and afterwards the mutated block
  is checked to satisfy Core's merkle check `MerkleChecked` and
  `witnessCommits`, so a failure named `stateless` cannot come from a stale
  commitment. For the changed last transaction the check is that the txid
  tree's root no longer matches (`merkleCommits` fails), a statement about
  the commitment itself.

  ## What this does and does not show

  The verdict says that every rule Bitcoin Core v28.0 applies at connect time
  (`BlockConnects`) holds for the block at height 481,824, against the coins
  it names, and that the named rule is the first to fail in each mutation.

  The coin set holds only the coins the block spends from earlier blocks:
  4,897 coins, for its 5,192 inputs less the 295 that spend an output created
  in the block (which the running view supplies), from the bundle of
  `Tests/BlockScriptsFull.lean`. The bundle records transactions without
  their heights, so every coin is at height 0, with the coinbase flag of its
  spent-from transaction. That leaves two checks trivially satisfied:
  coinbase maturity (no coin is both a coinbase output and younger than 100
  blocks) and the relative lock times of BIP68 (every coin's age is 481,824
  blocks). Real heights could only make a lock fail, which the real block
  never does. Finding them would take one explorer request per spent-from
  transaction (4,150 of them, hours at the explorers' rate limits). Nothing
  shows the coins were unspent on the real chain, and BIP30 is checked
  against these coins only (it is skipped here: the real header at 227,931,
  `bip34Hash`, is in the state, and BIP34 implies BIP30 on this chain).

  The chain state is built as `Tests/SoftForkBlocks.lean` builds one: the
  eleven headers before the block (median time past, BIP113) fetched by
  walking back `prevBlockHash` from the block, the first header of the
  difficulty period (479,808, whose hash is pinned below) because 481,824 is
  a retarget height, the real header at 227,931, and the genesis header at
  every other height, so the state's length is the height. The header rule
  checks the retarget the period's first header implies against the block's
  bits.

  One block, which Core accepted, connecting is evidence that the model
  agrees with Core on it, not a proof about other blocks. The P2WPKH
  mutation is the only one that exercises a native P2WPKH input: the single
  such input spends an output created in the same block, which is not in the
  coin set and cannot be changed through it.

  ## What runs by default

  The test runs only with `BTCLEAN_FULL_BLOCK_481824=1 lake test`, because
  it needs the bundle (`scripts/fetch_block_481824_prevouts.py`, about 2.5
  hours to build) and the run takes minutes. Without the variable it prints
  that it was skipped and passes.

  Runtime, measured on 2026-12-05 (compiled, one machine, the rest of the
  machine busy): the whole run takes 432 seconds (about 7 minutes; 313 seconds in a
  second run under `lake test`). The block
  connects in 59 seconds through `fastConnectBlockVerdict`, and the coinbase
  case, which runs every rule before `bad-cb-amount` including all the
  scripts, takes 45 seconds (27 in the second run). The remainder is authenticating and decoding
  the block and the bundle and building the state, and the other cases (not
  timed separately). The script rule alone took 646 seconds in an
  earlier run of `Tests/BlockScriptsFull.lean`, before the compiled fast
  paths for secp256k1 scalar multiplication and field inversion.
-/

namespace Tests.Block481824Connect

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow BtcLean.Serialize
open Tests.GoldenVectors Tests.BlockFixtures Tests.BlockScriptsFixture

/-- The height of the block. -/
def height : Nat := 481824

/-- The display hash of the first header of the difficulty period that
starts at 479,808 (the block 2,016 below), pinned here because the retarget
at 481,824 reads it. The header rule checks the retarget it implies. -/
def periodStartHash : String := "0000000000000000012e6060980c6475a9a8e62a1bf44b76c5d51f707d54522c"

/-- The height of the first header of the period. -/
def periodStartHeight : Nat := 479808

/-- Read, authenticate and decode block 481,824: its header hashes to the
pinned hash, its merkle and witness commitments hold, and its coinbase pushes
its height. -/
def loadBlock : IO Block := do
  let bytes ← IO.FS.readBinFile (← fetchFixture Tests.BlockScriptsFull.blockHash)
  let authentic := blockFixtureChecksOut Tests.BlockScriptsFull.blockHash bytes fun b =>
    decide b.MerkleChecked && decide b.witnessCommits
  let some (block, _) := Codec.decode (α := Block) (byteArrayToList bytes)
    | throw <| IO.userError "block 481824 does not decode"
  unless authentic && coinbaseCommitsHeight block height do
    throw <| IO.userError "block 481824 is not authenticated, or its coinbase does not push \
      its height"
  return block

/-- The coin set of the block's spends from earlier blocks, from the pinned
bundle, every coin at height 0. -/
def loadCoins (block : Block) : IO UtxoSet := do
  let bundled ← Tests.BlockScriptsFull.loadBundle
  match utxosOf (block.txs.val.map Tx.txid) block (bundled.map fun tx => (tx.txid, tx)) with
  | .ok utxos => return utxos
  | .error e => throw <| IO.userError e

/-- The hash-map form of a coin set, restricted to the outpoints the block
spends. -/
def coinMapOf (utxos : UtxoSet) (block : Block) : CoinMap :=
  (blockSpends block).foldl (init := (∅ : CoinMap)) fun coins o =>
    match utxos.lookup o with
    | some coin => coins.insert o coin
    | none => coins

/-- The fast chain state at the block's height: the previous headers as
`Tests/SoftForkBlocks.lean` builds them, and the coin set. -/
def stateOf (block : Block) (utxos : UtxoSet) : IO FastChainState := do
  let bip34 ← Tests.SoftForkBlocks.bip34Header
  let first ← Tests.SoftForkBlocks.loadHeader periodStartHash
  let state ← Tests.SoftForkBlocks.stateFor height block [bip34, (periodStartHeight, first)]
    utxos
  unless state.headers.length == height do
    throw <| IO.userError s!"the state has {state.headers.length} headers, not {height}"
  return ⟨state.headers, coinMapOf utxos block⟩

/-- The verdict's text: `connects` or the failed rule. -/
def verdictText : Except String FastChainState → String
  | .ok _ => "connects"
  | .error rule => rule

/-- The first rule of `blockConnectsRules` that fails on the block, in order,
or `connects`, optionally skipping `header`. The state is the one
`fastConnectBlockVerdict` builds, with the coins restricted to the keys the
block spends and creates. -/
def ruleVerdict (skipHeader : Bool) (state : FastChainState) (block : Block) : String :=
  let restricted := state.coins.restrict (txsCoinKeys block.txs.val)
  let input := connectInput ⟨state.headers, restricted⟩ block
  match (blockConnectsRules PowParams.mainnet ChainParams.mainnet).find? fun rule =>
      !(skipHeader && rule.1 == "header") && !rule.2.check input with
  | some rule => rule.1
  | none => "connects"

/-! ## Editing the encoded block -/

/-- The index of the first occurrence of `pattern` in `bytes`, counting from
`index`. -/
def findSub (pattern : List UInt8) : Nat → List UInt8 → Option Nat
  | index, [] => if pattern.isEmpty then some index else none
  | index, bytes@(_ :: rest) =>
    if pattern.isPrefixOf bytes then some index else findSub pattern (index + 1) rest

/-- `bytes` with the first occurrence of `pattern` replaced by `replacement`. -/
def replaceSub (bytes pattern replacement : List UInt8) : Option (List UInt8) :=
  (findSub pattern 0 bytes).map fun i =>
    bytes.take i ++ replacement ++ bytes.drop (i + pattern.length)

/-- The block with transaction `i` replaced by `tx`. -/
def withTx (block : Block) (i : Nat) (tx : Tx) : Option Block := do
  let txs ← CountedList.ofList? (block.txs.val.set i tx)
  return { block with txs }

/-- The block with transaction `i` replaced by the transaction `edit` makes
of its encoding, which must decode as exactly one transaction. -/
def editTx (block : Block) (i : Nat) (edit : List UInt8 → Option (List UInt8)) :
    Option Block := do
  let tx ← block.txs.val[i]?
  let bytes ← edit (Codec.encode tx)
  let some (tx', []) := Codec.decode (α := Tx) bytes | none
  withTx block i tx'

/-- The block with the witness commitment its coinbase records and the merkle
root its header records recomputed from its transactions. The header's proof
of work is not recomputed, so the result fails the header rule. -/
def rederive (block : Block) : Option Block := do
  let coinbase ← block.txs.val.head?
  let reserved ← coinbase.witnessReservedValue?
  let old ← coinbase.recordedWitnessCommitment?
  let new := witnessCommitment block.witnessRoot reserved
  let edited ← editTx block 0 fun bytes => replaceSub bytes old.1 new.1
  return { edited with
    header := { edited.header with merkleRoot := Merkle.root (edited.txs.val.map Tx.txid) } }

/-- The block with the last byte of the witness of transaction `i` (its last
byte before the lock time) changed. -/
def flipWitnessByte (block : Block) (i : Nat) : Option Block :=
  editTx block i fun bytes => do
    let index := bytes.length - 5
    let byte ← bytes[index]?
    return bytes.set index (byte ^^^ 1)

/-- The block with the first output of its coinbase raised by one satoshi. -/
def raiseCoinbase (block : Block) : Option Block := do
  let coinbase ← block.txs.val.head?
  let output ← coinbase.body.outputs.val.head?
  editTx block 0 fun bytes =>
    replaceSub bytes (Codec.encode output)
      (Codec.encode { output with value := output.value + 1 })

/-- The block with the first input of transaction `j` replaced by the first
input of transaction `i`, so that the outpoint is spent twice. -/
def spendTwice (block : Block) (i j : Nat) : Option Block := do
  let first ← (← block.txs.val[i]?).body.spends.head?
  let second ← (← block.txs.val[j]?).body.spends.head?
  editTx block j fun bytes => replaceSub bytes (Codec.encode second) (Codec.encode first)

/-! ## The run -/

/-- Print and compare one case: its name, the verdict and the expected one. -/
def report (name expected got : String) : IO Bool := do
  let pass := got == expected
  IO.println s!"  {name}: {got}{if pass then "" else s!" (expected {expected})"}"
  return pass

/-- A mutated block that must be built, with the case's name for the error. -/
def built (name : String) (block : Option Block) : IO Block := do
  match block with
  | some b => return b
  | none => throw <| IO.userError s!"{name}: the mutation could not be built"

/-- Run the cases of the module header. Returns `true` when the block connects
and every mutation fails with its rule. -/
def runAll : IO Bool := do
  let block ← loadBlock
  let utxos ← loadCoins block
  let state ← stateOf block utxos
  let txs := block.txs.val
  let own := txs.map Tx.txid
  -- The block connects.
  let t0 ← IO.monoMsNow
  let verdict := fastConnectBlockVerdict PowParams.mainnet ChainParams.mainnet state block
  let text ← IO.lazyPure fun _ => verdictText verdict
  let t1 ← IO.monoMsNow
  IO.println s!"block {height}: {txs.length} transactions, {(blockSpends block).length} inputs, \
    {state.coins.size} coins in the set, {state.headers.length} headers: {text} \
    ({(t1 - t0) / 1000} s)"
  let successorOk := match verdict with
    | .ok next =>
      next.height == height + 1
        && (blockSpends block).all (fun o => (next.coins[o]?).isNone)
        && (txs.head?.map fun cb => (next.coins[(⟨cb.txid, 0⟩ : OutPoint)]?).isSome)
          == some true
    | .error _ => false
  IO.println s!"  successor: height {height + 1}, spent coins gone, coinbase output present: \
    {successorOk}"
  let mut ok := text == "connects" && successorOk
  -- The mutated blocks that keep the header.
  let nonce := { block with header := { block.header with nonce := block.header.nonce + 1 } }
  ok := (← report "header nonce + 1" "header"
    (verdictText (fastConnectBlockVerdict PowParams.mainnet ChainParams.mainnet state nonce))) && ok
  let lastIndex := txs.length - 1
  let merkleBad ← built "merkle" (editTx block lastIndex fun bytes => do
    let byte ← bytes.getLast?
    return bytes.dropLast ++ [byte ^^^ 1])
  IO.println s!"  merkle root commits after the change: {decide merkleBad.merkleCommits}"
  ok := (← report "last transaction's lock time changed" "stateless"
    (verdictText (fastConnectBlockVerdict PowParams.mainnet ChainParams.mainnet state merkleBad)))
    && !decide merkleBad.merkleCommits && ok
  let segwitIndexes := (txs.zipIdx.filter fun (tx, _) => tx.isSegWit && !decide tx.Coinbase).map
    (·.2)
  let some witnessIndex := segwitIndexes.head?
    | throw <| IO.userError "the block has no SegWit transaction but its coinbase"
  let witnessBad ← built "witness" (flipWitnessByte block witnessIndex)
  IO.println s!"  after the witness change: merkle check passes {decide witnessBad.MerkleChecked}, \
    witness commits {decide witnessBad.witnessCommits}"
  ok := (← report s!"witness of transaction {witnessIndex} changed" "stateless"
    (verdictText (fastConnectBlockVerdict PowParams.mainnet ChainParams.mainnet state witnessBad)))
    && decide witnessBad.MerkleChecked && !decide witnessBad.witnessCommits && ok
  -- One spent coin removed.
  let some removed := (blockSpends block).find? fun o => (utxos.lookup o).isSome
    | throw <| IO.userError "no spent coin in the set"
  let removedState : FastChainState := ⟨state.headers, coinMapOf (utxos.erase removed) block⟩
  ok := (← report "one spent coin removed" "inputs"
    (verdictText (fastConnectBlockVerdict PowParams.mainnet ChainParams.mainnet removedState
      block))) && ok
  -- A SegWit transaction's spent coin with its amount raised.
  let segwitSpend := segwitIndexes.findSome? fun i =>
    (txs[i]?.bind (·.body.spends.head?)).filter fun o => (utxos.lookup o).isSome
  let some bumped := segwitSpend
    | throw <| IO.userError "no SegWit transaction spends a coin in the set"
  let bumpedState : FastChainState :=
    ⟨state.headers, coinMapOf (mutateCoin utxos bumped bumpAmount) block⟩
  ok := (← report "amount of a SegWit transaction's spent coin + 1" "scripts"
    (verdictText (fastConnectBlockVerdict PowParams.mainnet ChainParams.mainnet bumpedState
      block))) && ok
  -- The mutated blocks whose commitments are recomputed.
  let sanity := rederive block == some block
  IO.println s!"  recomputing the commitments of the real block changes nothing: {sanity}"
  ok := ok && sanity
  let some coins := utxos.blockSpentCoinsCore? height txs
    | throw <| IO.userError "Core's coin lists do not exist for the block"
  let p2wpkhIndex := (txs.zip coins).zipIdx.findSome? fun ((_, txCoins), i) =>
    if txCoins.any (coinKind · == "P2WPKH") then some i else none
  let some p2wpkh := p2wpkhIndex
    | throw <| IO.userError "no transaction spends a native P2WPKH output"
  -- The mutation flips the last witness byte of the transaction, which
  -- belongs to the P2WPKH input only when that is the last input.
  unless (coins[p2wpkh]?.bind List.getLast?).any (coinKind · == "P2WPKH") do
    throw <| IO.userError "the P2WPKH input is not the last input of its transaction"
  let p2wpkhBad ← built "P2WPKH" ((flipWitnessByte block p2wpkh).bind rederive)
  ok := (← report s!"witness of the P2WPKH spend (transaction {p2wpkh}) changed" "scripts"
    (ruleVerdict true state p2wpkhBad)) && decide p2wpkhBad.MerkleChecked
    && decide p2wpkhBad.witnessCommits && ok
  let plain := (txs.zipIdx.filter fun (tx, _) => !tx.isSegWit && !decide tx.Coinbase
    && tx.body.spends.head?.any fun o => !own.contains o.txid).map (·.2)
  let (some i, some j) := (plain.head?, plain[1]?)
    | throw <| IO.userError "fewer than two plain transactions"
  let doubled ← built "double spend" ((spendTwice block i j).bind rederive)
  ok := (← report s!"transaction {j} spends transaction {i}'s first input too" "inputs"
    (ruleVerdict true state doubled)) && decide doubled.MerkleChecked
    && decide doubled.witnessCommits && ok
  let rich ← built "coinbase" ((raiseCoinbase block).bind rederive)
  let t2 ← IO.monoMsNow
  ok := (← report "coinbase output + 1 satoshi" "bad-cb-amount"
    (ruleVerdict true state rich)) && decide rich.MerkleChecked && decide rich.witnessCommits
    && ok
  let t3 ← IO.monoMsNow
  IO.println s!"  the coinbase case took {(t3 - t2) / 1000} s"
  return ok

/-- The environment variable that turns the run on. -/
def envVar : String := Tests.BlockScriptsFull.envVar

/-- Run the cases when `BTCLEAN_FULL_BLOCK_481824` is set; otherwise report
that they were skipped and pass. -/
def check : IO Bool := do
  unless (← IO.getEnv envVar).isSome do
    IO.println s!"block 481824 through connectBlockVerdict skipped (set {envVar}=1 to run)"
    return true
  try
    let t0 ← IO.monoMsNow
    let ok ← runAll
    let t1 ← IO.monoMsNow
    let status := if ok then "all cases pass" else "FAILED"
    IO.println s!"block 481824 through connectBlockVerdict: {status} \
      ({(t1 - t0) / 1000} s)"
    return ok
  catch e =>
    IO.eprintln s!"block 481824 through connectBlockVerdict: {e}"
    return false

end Tests.Block481824Connect
