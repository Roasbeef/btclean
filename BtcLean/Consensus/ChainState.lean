import BtcLean.Consensus.BlockUnspendable
import BtcLean.Consensus.BlockCoreViewFast
import BtcLean.Consensus.ChainParams
import BtcLean.Consensus.Pow.Work
/-!
  # The chain state a block is connected onto

  Bitcoin Core v28.0 connects a block onto its active chain tip: the block
  index entry of the parent, which gives the height, the ancestors' headers
  (for the median time past, the retarget, BIP68 and the BIP34 ancestor
  test) and the cumulative work; and the coins view as it stands after the
  parent was connected. `ChainState` holds exactly that:

  * `headers`: the headers of the chain so far, tip-first, the genesis header
    last. The block connected next has height `headers.length`
    (`ChainState.height`), which is `pindexPrev->nHeight + 1`. Every
    contextual rule reads its context from this list, as the existing rules
    do: `medianTimePast headers` is the parent's median time past,
    the head of `ancestorHeaders headers.length headers h` is
    `GetAncestor(h)` of the parent for `h` below the height, and
    `chainWork headers` is the parent's `nChainWork` (unbounded; see
    `HeaderChain/Valid.lean` for its relation to Core's 256-bit value).
  * `utxos`: Core's coin set. It is built with `UtxoSet.applyTxsCore`
    (`Consensus/BlockUnspendable.lean`), so an output whose scriptPubKey is
    unspendable never enters it, as in Core's `AddCoin`
    (`src/coins.cpp:72`). This is the set `HaveCoin` reads in the BIP30
    check and `AccessCoin` reads in `CheckTxInputs`.

  `ChainState.genesis` is the state Core starts from: the genesis header
  alone, and an empty coin set. Core never connects the genesis block's
  transactions: `ConnectBlock` returns early when the block's hash is the
  genesis hash (`src/validation.cpp:2451-2455`), so the genesis coinbase's
  50 BTC output is not in the coin set and can never be spent.

  `ChainState.successor` is the state after connecting a block: its header
  on top of the list, and the block's transactions applied to the coin set
  with Core's action at the block's height, each output stamped with that
  height and with its transaction's coinbase shape (`UpdateCoins`,
  `validation.cpp:2679`; `AddCoins`, `coins.cpp:121-128`). The successor is
  defined for every block; the rule that says when a block may be connected
  is `BlockConnects` in `Consensus/ConnectBlock.lean`.

  Checked claims:

  * `ChainState.height_successor`: the successor's next height is one more
    than the state's.
  * `ChainState.headers_successor`: the successor's headers are the block's
    header on top of the state's.
  * `ChainState.chainWork_successor`: the successor's work is the state's
    work plus the block's `GetBlockProof`.
  * `ChainState.filteredOf_genesis`, `ChainState.filteredOf_successor`: the
    genesis state's coin set holds no unspendable coin, and a successor of a
    state whose set holds none holds none (`UtxoSet.FilteredOf utxos utxos`,
    `UtxoSet.filteredOf_self_iff`).
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- The state a block is connected onto: the chain's headers tip-first, the
genesis header last, and Core's coin set after the chain's blocks. -/
structure ChainState where
  /-- The headers of the chain, tip-first, the genesis header last. -/
  headers : List BlockHeader
  /-- Core's coin set after the chain's blocks, without unspendable
  outputs. -/
  utxos : UtxoSet

namespace ChainState

/-- The height of the block connected next onto the state: the number of
headers, `pindexPrev->nHeight + 1`. -/
def height (s : ChainState) : Nat := s.headers.length

/-- The cumulative work of the state's chain (`nChainWork` of the tip),
unbounded. -/
def work (s : ChainState) : Nat := chainWork s.headers

/-- The state Core starts from: the genesis header alone and an empty coin
set, since the genesis block is never connected
(`src/validation.cpp:2451-2455`). -/
def genesis (params : ChainParams) : ChainState :=
  ⟨[params.genesis.header], ∅⟩

/-- The state after connecting `block`: its header on top, and its
transactions applied to the coin set with Core's action at the state's next
height. -/
def successor (s : ChainState) (block : Block) : ChainState :=
  ⟨block.header :: s.headers, s.utxos.applyTxsCore s.height block.txs.val⟩

/-- The successor's next height is one more than the state's. -/
theorem height_successor (s : ChainState) (block : Block) :
    (s.successor block).height = s.height + 1 := by
  simp [successor, height]

/-- The successor's headers are the block's header on top of the state's. -/
theorem headers_successor (s : ChainState) (block : Block) :
    (s.successor block).headers = block.header :: s.headers := rfl

/-- The successor's work is the state's work plus the block's
`GetBlockProof`. -/
theorem chainWork_successor (s : ChainState) (block : Block) :
    (s.successor block).work = s.work + blockProof block.header.bits := by
  simp [successor, work, chainWork, Nat.add_comm]

/-- The genesis state's coin set holds only spendable coins: it is empty. -/
theorem filteredOf_genesis (params : ChainParams) :
    UtxoSet.FilteredOf (genesis params).utxos (genesis params).utxos :=
  UtxoSet.filteredOf_empty

/-- When a state's coin set holds only spendable coins, so does its
successor's, since Core's fold never inserts an unspendable output. -/
theorem filteredOf_successor {s : ChainState} (h : UtxoSet.FilteredOf s.utxos s.utxos)
    (block : Block) :
    UtxoSet.FilteredOf (s.successor block).utxos (s.successor block).utxos :=
  h.self_applyTxsCore

end ChainState

end BtcLean.Consensus
