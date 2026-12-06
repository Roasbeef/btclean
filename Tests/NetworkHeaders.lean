import Tests.SoftForkBlocks
import Std.Data.HashMap
/-!
  # Real testnet3, testnet4 and signet headers through the header rule

  `HeaderChainParams.headerRule` (which contains the BIP94 timewarp check;
  it accepts every header on testnet3 and signet) on short runs of real
  headers, fetched as JSON from mempool.space's esplora
  API (`/blocks/<height>`, the block at that height and the ones below it).
  Each fetched header must hash to the block id the API reports and link to
  the header below it, and the top header of each run must have the hash
  pinned here, so the run is authenticated by the pin, not by the API.

  As in `Tests/HeaderChain.lean`, the previous list of a header holds the
  real headers fetched and a stand-in everywhere else, so its length is the
  header's height. The stand-in is the all-zero header. Its bits, 0, are
  not the limit's, so a minimum-difficulty walk that ran past the fetched
  headers would stop at a stand-in, return 0, and fail the run rather than
  pass by accident; a median time past or retarget that read a stand-in
  would fail the same way.

  The runs:

  * Testnet3, heights 2,873,486 to 2,873,500, ending at Core's testnet3
    `defaultAssumeValid` block (`000000000000000465b1…90ad`, pinned from
    `chainparams.cpp:243`), with the 14 headers below them. The run has
    minimum-difficulty blocks (bits `0x1d00ffff`, timestamped more than 20
    minutes after their parent), and blocks after a minimum-difficulty block
    whose required bits come from the walk back to the last block not at the
    limit (`pow.cpp:31-34`). For each minimum-difficulty block, the same
    header with its time set to 20 minutes after its parent's is checked to
    require other bits.
  * Testnet4, heights 40,315 to 40,324 around the period boundary 40,320
    (the top, 40,324, pinned as `00000000f7a95cf6…fa21` from the first
    fetch), with the headers down to 40,295 and the first header of the
    ending period, 38,304. The run has minimum-difficulty blocks on both
    sides of the boundary. The boundary header
    is checked under BIP94: its retarget starts from the first header's
    bits, and the timewarp check applies to it. The same header timestamped
    601 seconds before its parent is checked to fail the timewarp part.
    The whole header rule cannot show this, because changing the time also
    changes the hash, so the mutated header fails the proof of work first.
  * Signet (with `BTCLEAN_NETWORK_HEADERS=1` only), heights 2,006 to 2,020
    around the retarget at 2,016 (the top pinned as `0000009e74638a37…1984`
    from the first fetch); the first header of the ending period is the
    signet genesis header.

  Testnet3 and testnet4 run under plain `lake test` (seven fetches between
  them, cached under the gitignored `Tests/fixtures/networks/`); signet runs
  only with `BTCLEAN_NETWORK_HEADERS=1`. The signet block-solution check is
  a block rule, not a header rule; `Tests/SignetBlocks.lean` runs it on
  real signet blocks.
-/

namespace Tests.NetworkHeaders

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow BtcLean.Serialize
open Tests.GoldenVectors Tests.BlockFixtures
open Tests.BlockScriptsFixture (displayHex)
open Tests.SoftForkBlocks (curlBatch)

/-- The pinned top of the testnet3 run: block 2,873,500, Core's testnet3
`defaultAssumeValid` block (`chainparams.cpp:243`). -/
def testnet3Top : Nat := 2873500

/-- The hash of testnet3 block 2,873,500 (`chainparams.cpp:243`). -/
def testnet3TopHash : String := "000000000000000465b1a66c9f386308e8c75acef9201f3f577811da09fc90ad"

/-- How many headers below the top the testnet3 window holds. -/
def testnet3Depth : Nat := 29

/-- How many headers, ending at the top, the testnet3 run checks. -/
def testnet3Checked : Nat := 15

/-- The period boundary of the testnet4 run. -/
def testnet4Boundary : Nat := 40320

/-- How many headers above the boundary the testnet4 window holds and
checks. -/
def testnet4Above : Nat := 4

/-- How many headers below the boundary the testnet4 run checks. -/
def testnet4Below : Nat := 5

/-- How many headers below the boundary the testnet4 window holds. -/
def testnet4Depth : Nat := 25

/-- The hash of testnet4 block 40,324, the top of the testnet4 run, pinned
from the first fetch. -/
def testnet4TopHash : String := "00000000f7a95cf6c3657345b179316b949559834015ff576cbe886c206afa21"

/-- The hash of signet block 2,020, the top of the signet run, pinned from
the first fetch. -/
def signetTopHash : String := "0000009e74638a372870c28aeff9f8b793a6220321a1c50b903627c245721984"

/-- Where a fetched batch of blocks is cached. -/
def batchPath (network : String) (height : Nat) : System.FilePath :=
  System.FilePath.mk "Tests" / "fixtures" / "networks" / network / s!"blocks-{height}.json"

/-- A header and its height read from one block object of the API's JSON, or
`none` when a field is missing or the header does not hash to the reported
id. -/
def headerOfJson (j : Lean.Json) : Option (Nat × BlockHeader) := do
  let height ← (j.getObjValAs? Nat "height").toOption
  let id ← (j.getObjValAs? String "id").toOption
  let version ← (j.getObjValAs? Nat "version").toOption
  let prev ← (j.getObjValAs? String "previousblockhash").toOption
  let merkle ← (j.getObjValAs? String "merkle_root").toOption
  let time ← (j.getObjValAs? Nat "timestamp").toOption
  let bits ← (j.getObjValAs? Nat "bits").toOption
  let nonce ← (j.getObjValAs? Nat "nonce").toOption
  let header : BlockHeader := ⟨UInt32.ofNat version, hashOfDisplay prev, hashOfDisplay merkle,
    UInt32.ofNat time, UInt32.ofNat bits, UInt32.ofNat nonce⟩
  if header.hash == hashOfDisplay id then some (height, header) else none

/-- The headers of a cached batch file, or `none` when it does not parse,
any header fails `headerOfJson`, or its first block is not at `height`. -/
def readBatch (file : System.FilePath) (height : Nat) : IO (Option (List (Nat × BlockHeader))) := do
  let text ← IO.FS.readFile file
  return match Lean.Json.parse text with
    | .ok j => match j.getArr? with
      | .ok arr =>
        let headers := arr.toList.filterMap headerOfJson
        if headers.length == arr.size && headers.head?.map (·.1) == some height then
          some headers
        else none
      | .error _ => none
    | .error _ => none

/-- Fetch (or reuse) the batch of blocks at and below `height` from `base`,
retrying up to four times a minute apart. -/
def loadBatch (network base : String) (height : Nat) : IO (List (Nat × BlockHeader)) := do
  let file := batchPath network height
  for round in List.range 4 do
    if ← file.pathExists then
      if let some headers ← readBatch file height then return headers
      IO.FS.removeFile file
    if round > 0 then IO.sleep 60000
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.println s!"fetching {base}/blocks/{height}"
    curlBatch base [(file, s!"/blocks/{height}")]
  if ← file.pathExists then
    if let some headers ← readBatch file height then return headers
  throw <| IO.userError s!"could not fetch {base}/blocks/{height}"

/-- The headers from `top` down to at least `bottom`, fetched in batches, as
a map from height to header. -/
def loadRange (network base : String) (top bottom : Nat) :
    IO (Std.HashMap Nat BlockHeader) := do
  let mut map : Std.HashMap Nat BlockHeader := {}
  let mut next := top
  while bottom ≤ next do
    let batch ← loadBatch network base next
    for (height, header) in batch do
      map := map.insert height header
    let lowest := (batch.map (·.1)).foldl min next
    if lowest == 0 then break
    next := lowest - 1
  return map

/-- The all-zero header, the stand-in for every header not fetched. -/
def standIn : BlockHeader := ⟨0, 0, 0, 0, 0, 0⟩

/-- Fetched headers in the form the checks read: `window` holds the headers
from `top` down to `bottom`, tip-first, and `below` is the list for heights
`bottom - 1` down to 0, stand-ins except for the fetched headers of
`extra`. `below` is built once and shared by every previous list. -/
structure Run where
  /-- The height of the head of `window`. -/
  top : Nat
  /-- The headers from `top` down, tip-first, contiguous. -/
  window : List BlockHeader
  /-- The previous list of the last header of `window`. -/
  below : List BlockHeader

/-- Build a run from a map holding every height from `top` down to `bottom`
and the extra heights `extra` below `bottom`. -/
def Run.ofMap (map : Std.HashMap Nat BlockHeader) (top bottom : Nat) (extra : List Nat) : Run :=
  let window := (List.range (top - bottom + 1)).map fun i => map.getD (top - i) standIn
  let sorted := (extra.filter (· < bottom)).mergeSort (· ≥ ·)
  -- Stand-ins from `bottom - 1` down to each extra height, then the header.
  let rec fill (from_ : Nat) : List Nat → List BlockHeader
    | [] => List.replicate from_ standIn
    | h :: rest => List.replicate (from_ - h - 1) standIn ++ map.getD h standIn :: fill h rest
  { top, window, below := fill bottom sorted }

/-- The header at `height` of the window. -/
def Run.header (r : Run) (height : Nat) : BlockHeader := (r.window[r.top - height]?).getD standIn

/-- The previous list of the window's header at `height`. -/
def Run.previous (r : Run) (height : Nat) : List BlockHeader :=
  r.window.drop (r.top - height + 1) ++ r.below

/-- Whether the window links by hash. -/
def Run.linked (r : Run) : Bool :=
  (r.window.zip r.window.tail).all fun (upper, lower) => upper.prevBlockHash == lower.hash

/-- Check the header rule at each height of `heights`, printing one
line per header; `true` when all pass. -/
def checkHeights (label : String) (P : HeaderChainParams) (r : Run) (heights : List Nat) :
    IO Bool := do
  let mut ok := true
  for height in heights do
    let header := r.header height
    let previous := r.previous height
    let pass := previous.length == height && P.headerRule.check (previous, header)
    let parentBits := (previous.head?.map (·.bits)).getD 0
    let kind :=
      if header.bits == P.pow.powLimitCompact then "minimum difficulty"
      else if parentBits == P.pow.powLimitCompact then "after a minimum-difficulty block"
      else if height % P.pow.interval == 0 then "retarget"
      else "carried"
    IO.println s!"{label} {height}: bits {header.bits.toNat}, {kind}: \
      {if pass then "accepted" else "REJECTED"}"
    ok := ok && pass
  return ok

/-- The minimum-difficulty headers among `heights`, and the headers right
after one that are not. -/
def minimumDifficulty (P : HeaderChainParams) (r : Run) (heights : List Nat) :
    List Nat × List Nat :=
  (heights.filter fun h => (r.header h).bits == P.pow.powLimitCompact,
    heights.filter fun h => (r.header h).bits != P.pow.powLimitCompact &&
      ((r.previous h).head?.map (·.bits)) == some P.pow.powLimitCompact)

/-- For each minimum-difficulty header among `heights`, the same header
timestamped 20 minutes after its parent requires other bits than the
limit's: `true` when every one does. -/
def minimumDifficultyMutations (P : HeaderChainParams) (r : Run) (heights : List Nat) : Bool :=
  heights.all fun h =>
    let previous := r.previous h
    let parentTime := (previous.head?.map (·.time)).getD 0
    P.pow.getNextWorkRequired (h - 1) previous (parentTime + 1200) != some P.pow.powLimitCompact

/-- The testnet3 run. -/
def testnet3 : IO Bool := do
  let top := testnet3Top
  let bottom := top - testnet3Depth
  let map ← loadRange "testnet3" "https://mempool.space/testnet/api" top bottom
  let r := Run.ofMap map top bottom []
  let P := HeaderChainParams.testnet3
  let pinned := (r.window.head?.map (·.hash)) == some (hashOfDisplay testnet3TopHash)
  let heights := (List.range testnet3Checked).map (top + 1 - testnet3Checked + ·)
  let run ← checkHeights "testnet3" P r heights
  let (minimum, after) := minimumDifficulty P r heights
  let mutations := minimumDifficultyMutations P r minimum
  IO.println s!"testnet3: pinned {pinned}, linked {r.linked}, {minimum.length} \
    minimum-difficulty, {after.length} after a minimum-difficulty block, \
    mutations rejected {mutations}"
  return pinned && r.linked && run && !minimum.isEmpty && !after.isEmpty && mutations

/-- The run around the period boundary `boundary`: the window from
`boundary + above` down to `boundary - depth`, and the first header of the
ending period, `boundary - interval`, which is the genesis header of `P`
when that height is 0 (the API's genesis object has no previous hash). -/
def boundaryRun (network base : String) (P : HeaderChainParams) (boundary above depth : Nat)
    (pinnedTop : String) : IO (Run × Bool) := do
  let interval := P.pow.interval
  let top := boundary + above
  let mut map ← loadRange network base top (boundary - depth)
  if boundary == interval then
    map := map.insert 0 P.genesis
  else
    let first ← loadBatch network base (boundary - interval)
    for (height, header) in first do
      if height == boundary - interval then map := map.insert height header
  let r := Run.ofMap map top (boundary - depth) [boundary - interval]
  let topHash := (r.window.head?.map (displayHex ·.hash)).getD "none"
  let pinned := topHash == pinnedTop
  IO.println s!"{network}: top {top} hash {topHash}, pinned {pinned}, linked {r.linked}"
  return (r, pinned && r.linked)

/-- The testnet4 run. -/
def testnet4 : IO Bool := do
  let P := HeaderChainParams.testnet4
  let boundary := testnet4Boundary
  let (r, auth) ← boundaryRun "testnet4" "https://mempool.space/testnet4/api" P boundary
    testnet4Above testnet4Depth testnet4TopHash
  let heights := (List.range (testnet4Above + testnet4Below + 1)).map
    (boundary - testnet4Below + ·)
  let run ← checkHeights "testnet4" P r heights
  let (minimum, after) := minimumDifficulty P r heights
  let mutations := minimumDifficultyMutations P r minimum
  -- The boundary header timestamped 601 seconds before its parent fails the
  -- timewarp part of the rule; the real one passes it.
  let header := r.header boundary
  let previous := r.previous boundary
  let parentTime := (previous.head?.map (·.time)).getD 0
  let warped := { header with time := parentTime - 601 }
  let timewarp := !(HeaderContext.timewarpRule P.pow).check (HeaderContext.onTop previous warped)
    && (HeaderContext.timewarpRule P.pow).check (HeaderContext.onTop previous header)
  IO.println s!"testnet4: {minimum.length} minimum-difficulty, {after.length} after a \
    minimum-difficulty block, mutations rejected {mutations}, timewarp mutation rejected \
    {timewarp}"
  return auth && run && !minimum.isEmpty && mutations && timewarp

/-- The signet run. -/
def signet : IO Bool := do
  let boundary := 2016
  let (r, auth) ← boundaryRun "signet" "https://mempool.space/signet/api"
    HeaderChainParams.signet boundary 4 30
    signetTopHash
  let run ← checkHeights "signet" HeaderChainParams.signet r
    ((List.range 15).map (boundary - 10 + ·))
  return auth && run

/-- The environment variable that adds the signet run. -/
def envVar : String := "BTCLEAN_NETWORK_HEADERS"

/-- Run the testnet3 and testnet4 runs, and the signet run when
`BTCLEAN_NETWORK_HEADERS` is set; `true` when all pass. -/
def check : IO Bool := do
  let t3 ← testnet3
  let t4 ← testnet4
  let full := (← IO.getEnv envVar).isSome
  let s ← if full then signet else pure true
  unless full do
    IO.println s!"network headers: signet skipped; set {envVar} to run it"
  return t3 && t4 && s

end Tests.NetworkHeaders
