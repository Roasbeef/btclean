import BtcLean.Consensus.ValidChain
import BtcLean.Impl.ISA.BlockRules.BlockStructure

/-!
  # The rules about the coins of a block

  A node checks these rules when it connects a block to the blocks before it. They
  read the coins that these blocks have left.

  Checked claims:
  * `blockConnects_iff`: a block connects exactly when it has the structure, meets
    the rule for a signet and meets the rules about the coins.
  * `CoinRules.exist`: a block that meets the rules about the coins has a coin for each
    input.
  * `stateAfter_eq`, `blocksConnect_reverse`: the state behind a list of blocks is the
    one of the consensus model.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Consensus BtcLean.Consensus.Pow

/-- These are the fields of `BlockConnects` that `ConnectBlock` checks. -/
structure CoinRules (params : ChainParams) (s : ChainState) (b : BtcLean.Block) : Prop where
  /-- No output replaces a coin, where BIP30 is enforced. -/
  bip30 : (bip30Rule params).Holds (s.headers, s.utxos, b)
  /-- The inputs have coins, and their values are right. -/
  inputs : (blockInputsCoreRule s.height).Holds (s.utxos, b)
  /-- The sum of the fees is in range. -/
  fees : (Rule.onCoins (fun _ => blockFeesRule) fun input => input.2.txs.val).Holds
    (connectInput s b)
  /-- The relative lock times are over. -/
  sequenceLocks : (Rule.onCoins
      (fun s => Rule.contramap
        (fun input => (s.height, s.headers, input.2, input.1)) (sequenceLocksRule params))
      fun input => input.2).Holds (connectInput s b)
  /-- The cost of the signature operations is within the limit. -/
  sigOpCost : (Rule.onCoins
      (fun s => connectBlockSigOpCostRule params.scriptFlags s.height) fun input => input.2).Holds
    (connectInput s b)
  /-- Each script accepts. -/
  scripts : (Rule.onCoins
      (fun s => Script.connectBlockScriptsRule params.scriptFlags s.height)
      fun input => input.2).Holds (connectInput s b)
  /-- The coinbase takes at most the fees and the subsidy. -/
  coinbaseAmount : (Rule.onCoins (fun s => coinbaseAmountRule params s.height)
      fun input => input.2).Holds (connectInput s b)

/-- The number of coins that the block spends. The coinbase spends none. -/
def spendCount (b : BtcLean.Block) : Nat := (b.txs.val.tail.map (·.body.inputs.val.length)).sum

/-- Each input finds its coin when the transactions are connected in their order. -/
def CoinsExist (s : ChainState) (b : BtcLean.Block) : Prop :=
  (s.utxos.blockSpentCoinsCore? s.height b.txs.val).isSome

variable {pow : PowParams} {params : ChainParams} {s : ChainState} {b : BtcLean.Block}

/-- The rules about the coins need the coins. -/
theorem CoinRules.exist (h : CoinRules params s b) : CoinsExist s b := by
  obtain ⟨_, coins, _⟩ := h.fees
  exact Option.isSome_iff_exists.mpr ⟨_, coins⟩

/-- The rules of the consensus model are these three parts. -/
theorem blockConnects_iff : BlockConnects pow params s b ↔
    BlockStructure pow params s b ∧ (signetSolutionRule params).Holds b ∧ CoinRules params s b :=
  ⟨fun h => ⟨.of_connects h, h.signet, h.bip30, h.inputs, h.fees, h.sequenceLocks, h.sigOpCost,
      h.scripts, h.coinbaseAmount⟩,
    fun ⟨one, two, three⟩ => ⟨one.header, two, one.stateless, one.coinbaseHeight, one.finality,
      three.bip30, three.inputs, three.fees, three.sequenceLocks, three.sigOpCost, three.scripts,
      three.coinbaseAmount⟩⟩

/-- The state behind these blocks. The newest block comes first. The genesis block
is not in the list. -/
def stateAfter (params : ChainParams) : List BtcLean.Block → ChainState
  | [] => .genesis params
  | b :: l => (stateAfter params l).successor b

/-- The consensus model has the oldest block first. -/
theorem stateAfter_eq (l : List BtcLean.Block) :
    stateAfter params l = (ChainState.genesis params).successors l.reverse := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [stateAfter, ih, List.reverse_cons, ChainState.successors, ChainState.successors,
      List.foldl_append]
    rfl

/-- One more block connects to the blocks before it. -/
theorem blocksConnect_reverse (l : List BtcLean.Block) :
    BlocksConnect pow params (.genesis params) (b :: l).reverse ↔
      BlocksConnect pow params (.genesis params) l.reverse ∧
        BlockConnects pow params (stateAfter params l) b := by
  rw [List.reverse_cons, blocksConnect_append_iff, ← stateAfter_eq]
  exact and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- The height of the next block. -/
theorem height_stateAfter (l : List BtcLean.Block) :
    (stateAfter params l).height = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [stateAfter, ChainState.height_successor, ih, List.length_cons]

end BtcLean.Impl.ISA.BlockRules
