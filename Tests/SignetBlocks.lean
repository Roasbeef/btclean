import Tests.SoftForkBlocks
/-!
  # The signet block-solution rule on real signet blocks

  `signetSolutionRule ChainParams.signet` (`Consensus/SignetSolution.lean`,
  Core's `CheckSignetBlockSolution`) on two real blocks of the default
  signet, fetched raw from mempool.space's signet esplora API and cached
  under the gitignored `Tests/fixtures/networks/signet/`. Each block must
  decode, re-encode to the same bytes, hash to the pinned hash and pass
  Core's merkle check, so the run is authenticated by the pin, not by the
  API.

  * Block 2,016 (`0000008fd8c10e65…a674`), one transaction. Its hash is in
    the signet header run of `Tests/NetworkHeaders.lean`, which links it to
    the pinned top of that run.
  * Block 199,999 (`000001232eb7ece8…3c2d`), 42 transactions, so the signet
    merkle root is computed over many leaves. Pinned from the first fetch.

  For each block: the real block passes; the same block with its time or
  previous hash changed fails, since the solution signs both; the same
  block with its nonce changed passes, since the solution does not sign the
  nonce (BIP325 leaves it free for the proof-of-work search); a byte of the
  solution flipped fails; and the solution removed fails under the default
  1-of-2 challenge but passes under the challenge `OP_TRUE`, which is the
  path for a block without a solution. For block 199,999, dropping its last
  transaction changes the signet merkle root and fails. Under mainnet's
  parameters, which carry no challenge, every mutated block passes the
  rule.

  The elaboration-time guards below check `clearSignetSection`, the solution
  parser and the committed header data on small inputs built here.
-/

namespace Tests.SignetBlocks

open BtcLean BtcLean.Consensus BtcLean.Script BtcLean.Serialize
open Tests.GoldenVectors Tests.BlockFixtures
open Tests.SoftForkBlocks (curlBatch)

set_option linter.hashCommand false

/-! ## Small inputs -/

/-- A witness commitment script: `OP_RETURN`, a 36-byte push of the BIP141
header and 32 zero bytes. -/
def commitment : List UInt8 := [0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed] ++ List.replicate 32 0

-- A signet push after the commitment: the solution is the bytes after the
-- header, and the push is written back as the header alone.
#guard clearSignetSection none (commitment ++ [0x08] ++ signetHeader ++ [1, 2, 3, 4]) ==
  (some [1, 2, 3, 4], commitment ++ [0x04] ++ signetHeader)
-- A push of the header alone carries no solution and is written back
-- unchanged.
#guard clearSignetSection none (commitment ++ [0x04] ++ signetHeader) ==
  (none, commitment ++ [0x04] ++ signetHeader)
-- Only the first signet push counts; a later one is written back whole.
#guard clearSignetSection none
    (commitment ++ [0x05] ++ signetHeader ++ [9] ++ [0x05] ++ signetHeader ++ [7]) ==
  (some [9], commitment ++ [0x04] ++ signetHeader ++ [0x05] ++ signetHeader ++ [7])
-- A push written with `OP_PUSHDATA1` is written back minimally, and an empty
-- `OP_PUSHDATA1` push loses its length byte, as `CScript() << opcode` does.
#guard (clearSignetSection none ([0x4c, 0x05] ++ signetHeader ++ [9] ++ [0x4c, 0x00])).2 ==
  [0x04] ++ signetHeader ++ [0x4c]
-- Tokenizing stops at a truncated push; the bytes from there on are dropped.
#guard clearSignetSection none ([0x05] ++ signetHeader ++ [9] ++ [0x02, 0xff]) ==
  (some [9], [0x04] ++ signetHeader)

-- The solution is a scriptSig and a witness stack with nothing after them.
#guard (decodeSignetSolution [0x00, 0x00]).isSome
#guard (decodeSignetSolution [0x01, 0x51, 0x01, 0x01, 0x07]).map
    (fun (s, w) => (s.code.val, w.val.map Subtype.val)) == some ([0x51], [[0x07]])
#guard (decodeSignetSolution [0x00, 0x00, 0x00]).isNone
#guard (decodeSignetSolution [0x02, 0x51]).isNone

-- The committed header data is 72 bytes: version, previous hash, the given
-- merkle root and time.
#guard (signetBlockData ChainParams.signet.genesis.header 0).length == 72
#guard signetBlockData ChainParams.signet.genesis.header 0 ==
  Codec.encode ChainParams.signet.genesis.header.version
    ++ Codec.encode ChainParams.signet.genesis.header.prevBlockHash
    ++ Codec.encode (0 : Hash256) ++ Codec.encode ChainParams.signet.genesis.header.time

/-- The signet genesis block with its nonce set to 0: not the genesis block,
and without a witness commitment. -/
def notGenesis : Block :=
  { ChainParams.signet.genesis with
    header := { ChainParams.signet.genesis.header with nonce := 0 } }

-- The signet genesis block passes; the same block with another nonce has no
-- witness commitment and fails, and mainnet's parameters accept it.
#guard (signetSolutionRule ChainParams.signet).check ChainParams.signet.genesis
#guard !(signetSolutionRule ChainParams.signet).check notGenesis
#guard (signetSolutionRule ChainParams.mainnet).check notGenesis

/-! ## Real blocks -/

/-- The signet esplora API. -/
def base : String := "https://mempool.space/signet/api"

/-- Block 2,016 of the default signet. -/
def block2016Hash : String := "0000008fd8c10e65008a81307f7586d6031d5b6dc6c29b56665eaa32c66ca674"

/-- Block 199,999 of the default signet, 42 transactions. -/
def block199999Hash : String :=
  "000001232eb7ece8819d252c2f90fca2ee99fd249549af96e32ed14b61093c2d"

/-- Where a signet block is cached, by display hash. -/
def blockPath (hash : String) : System.FilePath :=
  System.FilePath.mk "Tests" / "fixtures" / "networks" / "signet" / s!"block-{hash}.bin"

/-- Fetch (or reuse) the signet block with display hash `hash`: it must
decode, re-encode to the same bytes, hash to `hash` and commit to its
transactions. Retries up to four times a minute apart. -/
def loadBlock (hash : String) : IO Block := do
  let file := blockPath hash
  for round in List.range 4 do
    if ← file.pathExists then
      let bytes ← IO.FS.readBinFile file
      if blockFixtureChecksOut hash bytes (fun b => decide b.merkleCommits) then
        if let some (b, []) := Codec.decode (α := Block) (byteArrayToList bytes) then return b
      IO.FS.removeFile file
    if round > 0 then IO.sleep 60000
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.println s!"fetching {base}/block/{hash}/raw"
    curlBatch base [(file, s!"/block/{hash}/raw")]
  throw <| IO.userError s!"could not fetch signet block {hash}"

/-- A transaction with the scriptPubKey of output `index` replaced. -/
def withOutputScript (tx : Tx) (index : Nat) (script : Script) : Tx :=
  match tx with
  | .legacy body h => .legacy (body.setOutputScript index script) h
  | .empty version lockTime => .empty version lockTime
  | .segwit version inputs outputs lockTime h =>
    .segwit version inputs
      ⟨outputs.val.modify index (fun o => { o with scriptPubKey := script }),
        by simpa using outputs.property⟩ lockTime h

/-- The block with its coinbase's witness commitment script changed by `f`;
the block itself when it has no coinbase or no commitment, or when the new
script does not fit. -/
def mapCommitment (b : Block) (f : List UInt8 → List UInt8) : Block :=
  match b.txs.val, b.txs.property with
  | coinbase :: rest, h =>
    match coinbase.witnessCommitmentIndex? with
    | some index =>
      let old := ((coinbase.body.outputs.val[index]?).map (·.scriptPubKey.code.val)).getD []
      match CountedList.ofList? (f old) with
      | some code =>
        { b with txs := ⟨withOutputScript coinbase index ⟨code⟩ :: rest, by simpa using h⟩ }
      | none => b
    | none => b
  | [], _ => b

/-- The first position in `bytes` where `signetHeader` starts. -/
def headerPosition (bytes : List UInt8) : Option Nat :=
  (List.range bytes.length).find? fun i => (bytes.drop i).take 4 == signetHeader

/-- Flip the byte `offset` bytes after the end of the signet header. -/
def flipSolutionByte (offset : Nat) (bytes : List UInt8) : List UInt8 :=
  match headerPosition bytes with
  | some i => bytes.modify (i + 4 + offset) (· ^^^ 0x01)
  | none => bytes

/-- The block's signet section removed: the commitment script as
`FetchAndClearCommitmentSection` rewrites it. -/
def stripSolution (b : Block) : Block :=
  mapCommitment b fun bytes => (clearSignetSection none bytes).2

/-- The signet parameters with the challenge `OP_TRUE`. -/
def opTrueSignet : ChainParams :=
  { ChainParams.signet with signetChallenge := some ⟨⟨[0x51], by decide⟩⟩ }

/-- The signet rule on a block under the default signet parameters. -/
def passes (b : Block) : Bool := (signetSolutionRule ChainParams.signet).check b

/-- Run the cases on one block, printing one line per case; `true` when every
case gives the expected verdict. -/
def runBlock (label : String) (b : Block) (dropLast : Bool) : IO Bool := do
  let header := b.header
  let mutated : List (String × Block × Bool) :=
    [("real block", b, true),
      ("time + 1", { b with header := { header with time := header.time + 1 } }, false),
      ("previous hash changed",
        { b with header := { header with prevBlockHash := hashOfDisplay block2016Hash } }, false),
      ("nonce + 1 (not signed)", { b with header := { header with nonce := header.nonce + 1 } },
        true),
      ("solution byte flipped", mapCommitment b (flipSolutionByte 10), false),
      ("solution removed", stripSolution b, false)]
  let dropped : List (String × Block × Bool) :=
    if dropLast then
      match b.txs.val, b.txs.property with
      | coinbase :: rest, h =>
        [("last transaction dropped",
          { b with txs := ⟨coinbase :: rest.dropLast, by
            simp only [List.length_cons, List.length_dropLast] at h ⊢; omega⟩ }, false)]
      | [], _ => []
    else []
  let mut ok := true
  for (name, block, expected) in mutated ++ dropped do
    let verdict := passes block
    let mainnet := (signetSolutionRule ChainParams.mainnet).check block
    let good := verdict == expected && mainnet
    IO.println s!"signet {label}, {name}: {if verdict then "accepted" else "rejected"}\
      {if good then "" else " (UNEXPECTED)"}"
    ok := ok && good
  let opTrue := (signetSolutionRule opTrueSignet).check (stripSolution b)
  IO.println s!"signet {label}, solution removed under OP_TRUE: \
    {if opTrue then "accepted" else "REJECTED"}"
  return ok && opTrue

/-- Fetch the two blocks and run the cases; `true` when all pass. -/
def check : IO Bool := do
  let b2016 ← loadBlock block2016Hash
  let b199999 ← loadBlock block199999Hash
  let first ← runBlock "2016" b2016 false
  let second ← runBlock "199999" b199999 true
  IO.println s!"signet blocks: {b2016.txs.val.length} and {b199999.txs.val.length} transactions"
  return first && second && b199999.txs.val.length == 42

end Tests.SignetBlocks
