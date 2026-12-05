import BtcLean.Consensus.HeaderChain.ForkChoice
import Tests.Pow
import Tests.HeaderTime
/-!
  # Header chains and fork choice

  Finite checks of the header acceptance rule, valid header chains, and fork
  choice (`BtcLean/Consensus/HeaderChain/`). Each `#guard` evaluates one
  case at build time.

  Mainnet: the genesis header alone and genesis with block 1 (both from
  `Tests/GoldenVectors.lean`) are valid chains under
  `HeaderChainParams.mainnet`, and the second has more work.

  Any change to a real header changes its hash, so a mutated mainnet header
  also fails proof of work. The mutation cases therefore run twice: on
  block 1, where the guard checks that the targeted part fails, and on a
  synthetic chain under test parameters whose limit is `2 ^ 256 - 1`, with
  bits `0x2100ffff` (target `2 ^ 256 - 2 ^ 240`, which nearly every hash
  meets) and retargeting off, where the guard also checks that every other
  part still passes, so the rejection comes from the targeted part alone.

  The real runs reuse headers inlined in `Tests/HeaderTime.lean` and
  `Tests/Pow.lean`. The header rule reads, of the previous list, only its
  head (the link and, off a boundary, the bits), its first eleven headers
  (median time past), the header `interval - 1` below the head (at a
  boundary), and its length (the height). The list below the inlined
  headers is filled with stand-ins to the right length, so these runs
  assume that the headers outside the inlined ones are a valid chain of
  that length; that assumption, and the heights themselves, are not
  checked here.

  * Headers 156,114 to 156,124 each have their eleven real predecessors in
    the run, and none is at a period boundary, so every part the rule reads
    is real except the height. Each passes the composed mainnet rule.
  * The retargets at 32,256 and 870,912 have the real last and first header
    of their period. Their median-time-past windows are copies of the last
    header, so for them the timestamp part only shows that the header's time
    exceeds its parent's; that is not Core's window.
-/

namespace Tests.HeaderChain

open BtcLean BtcLean.Consensus BtcLean.Consensus.Pow Tests.GoldenVectors

set_option linter.hashCommand false

/-! ## Mainnet genesis and block 1 -/

/-- A header with every field zero, the fallback when a decode fails. -/
def zeroHeader : BlockHeader := ⟨0, 0, 0, 0, 0, 0⟩

/-- Block 1's header. -/
def block1 : BlockHeader := (Tests.Pow.headerOfHex block1HeaderHex).getD zeroHeader

/-- The mainnet genesis header. -/
def genesis : BlockHeader := HeaderChainParams.mainnet.genesis

-- The genesis header of the parameters is the one decoded from the genesis
-- block bytes, and block 1 decodes.
#guard Tests.Pow.genesisHeader == some genesis
#guard (Tests.Pow.headerOfHex block1HeaderHex).isSome

-- The genesis header alone is a valid chain; the empty list is not.
#guard HeaderChainParams.mainnet.checkHeaderChain [genesis]
#guard !HeaderChainParams.mainnet.checkHeaderChain []

-- Genesis and block 1 form a valid chain with more work than genesis alone.
#guard HeaderChainParams.mainnet.checkHeaderChain [block1, genesis]
#guard decide (chainWork [genesis] < chainWork [block1, genesis])
#guard chainWork [genesis] == 0x100010001 && chainWork [block1, genesis] == 0x200020002

-- Block 1 is not a valid chain on its own, and a list that does not end in
-- genesis is not valid.
#guard !HeaderChainParams.mainnet.checkHeaderChain [block1]
#guard !HeaderChainParams.mainnet.checkHeaderChain [genesis, block1]

/-- The parts of the header rule for `header` on top of `previous`: link,
proof of work, required bits, time after the median time past, version. -/
def parts (P : HeaderChainParams) (previous : List BlockHeader) (header : BlockHeader) :
    List Bool :=
  [HeaderChainParams.linkRule.check (previous, header),
    P.pow.proofOfWorkRule.check header,
    P.pow.requiredBitsRule.check (HeaderContext.onTop previous header).toDifficultyContext,
    HeaderContext.timeAfterMedianRule.check (HeaderContext.onTop previous header),
    P.version.versionRule.check (HeaderContext.onTop previous header)]

-- The parts of the composed rule are exactly the five listed checks.
#guard parts HeaderChainParams.mainnet [genesis] block1 == [true, true, true, true, true]

-- Mutations of block 1: each is rejected, and the targeted part fails.
#guard let h := { block1 with bits := 0x1d00fffe }
  !HeaderChainParams.mainnet.headerRule.check ([genesis], h)
    && (parts HeaderChainParams.mainnet [genesis] h)[2]! == false
#guard let h := { block1 with prevBlockHash := 0 }
  !HeaderChainParams.mainnet.headerRule.check ([genesis], h)
    && (parts HeaderChainParams.mainnet [genesis] h)[0]! == false
#guard let h := { block1 with nonce := block1.nonce + 1 }
  !HeaderChainParams.mainnet.headerRule.check ([genesis], h)
    && parts HeaderChainParams.mainnet [genesis] h == [true, false, true, true, true]
#guard let h := { block1 with time := genesis.time }
  !HeaderChainParams.mainnet.headerRule.check ([genesis], h)
    && (parts HeaderChainParams.mainnet [genesis] h)[3]! == false

/-! ## Isolated rejections under test parameters -/

/-- Test proof-of-work parameters: limit `2 ^ 256 - 1`, no retargeting. -/
def easyPow : PowParams where
  powLimit := 2 ^ 256 - 1
  targetTimespan := 14 * 24 * 60 * 60
  targetSpacing := 10 * 60
  allowMinDifficultyBlocks := false
  noRetargeting := true
  enforceBip94 := false

/-- The bits of every synthetic header, target `0xffff * 256 ^ 30`. -/
def easyBits : UInt32 := 0x2100ffff

/-- The synthetic genesis header. -/
def easyGenesis : BlockHeader := ⟨1, 0, 0, 1000, easyBits, 0⟩

/-- Test parameters: the easy proof of work, mainnet version heights, and the
synthetic genesis. -/
def easy : HeaderChainParams := ⟨easyPow, HeaderVersionParams.mainnet, easyGenesis⟩

/-- A synthetic header on top of `parent` with the given time and nonce. -/
def child (parent : BlockHeader) (time : UInt32) (nonce : UInt32 := 0) : BlockHeader :=
  ⟨1, parent.hash, 0, time, easyBits, nonce⟩

/-- A synthetic chain of four headers with times 1000, 1010, 1020, 1012 from
genesis up, tip-first; the tip's time is below its parent's. -/
def easyChain : List BlockHeader :=
  let h1 := child easyGenesis 1010
  let h2 := child h1 1020
  let h3 := child h2 1012
  [h3, h2, h1, easyGenesis]

/-- The tip of `easyChain`. -/
def easyTip : BlockHeader := easyChain.headD zeroHeader

#guard decide (setCompact easyBits = 0xffff * 256 ^ 30) && easyPow.deriveTarget easyBits ==
  some (0xffff * 256 ^ 30)
#guard easy.checkHeaderChain easyChain
-- The median time past of `easyChain` is the median of 1000, 1010, 1020,
-- 1012: sorted, the element at index 2 is 1012.
#guard medianTimePast easyChain == 1012

-- Each mutation of a header on top of `easyChain` fails exactly its targeted
-- part; every other part passes.
#guard parts easy easyChain (child easyTip 1013) == [true, true, true, true, true]
#guard parts easy easyChain { child easyTip 1013 with bits := 0x2100fffe } ==
  [true, true, false, true, true]
#guard parts easy easyChain { child easyTip 1013 with prevBlockHash := 0 } ==
  [false, true, true, true, true]
#guard parts easy easyChain (child easyTip 1012) == [true, true, true, false, true]
#guard parts easy easyChain (child easyTip 1011) == [true, true, true, false, true]
#guard !easy.headerRule.check (easyChain, child easyTip 1012)
#guard easy.headerRule.check (easyChain, child easyTip 1013)
-- Bad proof of work: a target of 1, which the hash does not meet (the bits
-- part fails as well).
#guard let h := { child easyTip 1013 with bits := 0x01010000 }
  easyPow.deriveTarget 0x01010000 == some 1 && (parts easy easyChain h)[1]! == false
-- Bad proof of work alone: with the limit lowered to `2 ^ 255`, the header's
-- target is above the limit, so the range check of `CheckProofOfWork` fails
-- while the bits are still the required ones.
#guard parts { easy with pow.powLimit := 2 ^ 255 } easyChain (child easyTip 1013) ==
  [true, false, true, true, true]
-- A chain with a mutated header inside it is not valid.
#guard !easy.checkHeaderChain (child easyTip 1012 :: easyChain)
#guard easy.checkHeaderChain (child easyTip 1013 :: easyChain)

/-! ## Mainnet headers 156,114 to 156,124 -/

/-- The previous list of the run's header at `height`: the run's headers below
it, then stand-ins for heights 156,102 down to 0. -/
def runPrevious (height : Nat) : List BlockHeader :=
  Tests.HeaderTime.run.drop (156124 - height + 1) ++ List.replicate 156103 genesis

#guard (runPrevious 156114).length == 156114
#guard (runPrevious 156124).length == 156124
-- No header of the run is at a period boundary.
#guard (List.range 22).all fun offset => (156103 + offset) % 2016 != 0
-- Each of the eleven headers with a full window passes the composed mainnet
-- rule, and every part of it.
#guard (List.range 11).all fun offset =>
  let height := 156114 + offset
  let header := (Tests.HeaderTime.runAt height).getD zeroHeader
  HeaderChainParams.mainnet.headerRule.check (runPrevious height, header)
    && parts HeaderChainParams.mainnet (runPrevious height) header ==
      [true, true, true, true, true]
-- With its time set to the median time past of its predecessors, block
-- 156,114 is rejected by the timestamp part (and, its hash changing, by proof
-- of work).
#guard let header := (Tests.HeaderTime.runAt 156114).getD zeroHeader
  let previous := runPrevious 156114
  let late := { header with time := UInt32.ofNat (medianTimePast previous) }
  !HeaderChainParams.mainnet.headerRule.check (previous, late)
    && (parts HeaderChainParams.mainnet previous late)[3]! == false

/-! ## Retargets at 32,256 and 870,912 -/

/-- The header rule at a retarget, with the previous list holding the last
header, 2014 copies of it, the first header of the period, and copies of the
first header down to height 0. -/
def retargetAccepted (height : Nat) (firstHex lastHex nextHex : String) : Bool :=
  match Tests.Pow.headerOfHex firstHex, Tests.Pow.headerOfHex lastHex,
      Tests.Pow.headerOfHex nextHex with
  | some first, some last, some next =>
    let previous :=
      last :: List.replicate 2014 last ++ first :: List.replicate (height - 2016) first
    previous.length == height
      && HeaderChainParams.mainnet.headerRule.check (previous, next)
      && parts HeaderChainParams.mainnet previous next == [true, true, true, true, true]
      -- The last header's own bits are not accepted at the boundary.
      && (parts HeaderChainParams.mainnet previous { next with bits := last.bits })[2]! == false
  | _, _, _ => false

#guard retargetAccepted 32256 Tests.Pow.header30240 Tests.Pow.header32255 Tests.Pow.header32256
#guard retargetAccepted 870912 Tests.Pow.header868896 Tests.Pow.header870911
  Tests.Pow.header870912

/-! ## Fork choice -/

-- Between genesis alone and genesis with block 1, the longer chain is
-- preferred and genesis alone is not.
#guard HeaderChainParams.mainnet.isPreferredHeaderChain [[genesis], [block1, genesis]]
  [block1, genesis]
#guard !HeaderChainParams.mainnet.isPreferredHeaderChain [[genesis], [block1, genesis]] [genesis]

/-- Two branches from the synthetic genesis: one of two headers above
genesis, one of three. -/
def shortBranch : List BlockHeader :=
  [child (child easyGenesis 1001) 1002, child easyGenesis 1001, easyGenesis]

/-- The longer branch, forking at genesis. -/
def longBranch : List BlockHeader :=
  let a := child easyGenesis 1003
  let b := child a 1004
  [child b 1005, b, a, easyGenesis]

/-- An invalid candidate with more headers: a header at the median on top of
the long branch. -/
def invalidBranch : List BlockHeader := child (longBranch.headD zeroHeader) 1003 :: longBranch

#guard easy.checkHeaderChain shortBranch && easy.checkHeaderChain longBranch
#guard !easy.checkHeaderChain invalidBranch
#guard decide (chainWork shortBranch < chainWork longBranch)
#guard decide (chainWork longBranch < chainWork invalidBranch)
-- The long branch is preferred over the short one; the invalid candidate,
-- although it has more work, does not displace it.
#guard easy.isPreferredHeaderChain [shortBranch, longBranch, invalidBranch] longBranch
#guard !easy.isPreferredHeaderChain [shortBranch, longBranch, invalidBranch] shortBranch
#guard !easy.isPreferredHeaderChain [shortBranch, longBranch, invalidBranch] invalidBranch
-- Two branches of equal work are both preferred: consensus does not break
-- the tie.
#guard let other :=
    [child (child easyGenesis 1001 7) 1002 7, child easyGenesis 1001 7, easyGenesis]
  other != shortBranch && chainWork other == chainWork shortBranch
    && easy.isPreferredHeaderChain [shortBranch, other] shortBranch
    && easy.isPreferredHeaderChain [shortBranch, other] other

end Tests.HeaderChain
