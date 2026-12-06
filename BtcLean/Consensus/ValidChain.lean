import BtcLean.Consensus.ConnectBlock
import BtcLean.Consensus.ForkChoice
import BtcLean.Consensus.HeaderChain.Valid
/-!
  # Valid block chains and fork choice over them

  A block chain is a list of blocks, oldest first, the genesis block first.
  `ValidChain pow params blocks` holds when the first block has the genesis
  header and every later block connects (`BlockConnects`) onto the state the
  blocks before it produce, starting from `ChainState.genesis`. This is
  Core's notion of a chain whose every block was connected: a block whose
  parent failed is never connected (`bad-prevblk`, `src/validation.cpp:4312,
  4353`), and here a block is checked only against the state its parent's
  connection produced. Core identifies the genesis block by its hash and
  never validates or connects it (`validation.cpp:2451-2455`), so only its
  header is compared with the parameters' and its transactions are not read.

  `connectBlocks` folds `connectBlock` over a list of blocks;
  `connectBlocks_eq_some_iff` relates it to `BlocksConnect`, and
  `checkValidChain` decides `ValidChain`.

  ## Headers and work

  The headers of a block chain, tip-first, are `blockChainHeaders blocks`.
  Every block's `BlockConnects` includes the header rule against the headers
  below it, so a valid block chain's headers form a valid header chain
  (`ValidChain.validHeaderChain`), and every theorem of
  `HeaderChain/Valid.lean` applies to them: proof of work on every header,
  hash linkage to genesis, nondecreasing median time past, the retarget
  bounds, and strictly increasing work.

  The work of a block chain is the chain work of its headers. As in
  `HeaderChain/Valid.lean` it is the unbounded sum; Core's 256-bit
  `nChainWork` equals it while it stays below `2 ^ 256`
  (`coreChainWork_eq_chainWork_of_lt`), a hypothesis about the size of real
  chains rather than a consensus rule. `BlockChainWorkBound.lean` relates
  `PreferredBlockChain` to Core's wrapped comparison under that hypothesis,
  and discharges it on mainnet for chains of at most 216,063 blocks.

  ## Fork choice

  `PreferredBlockChain` instantiates `Preferred` (`Consensus/ForkChoice.lean`)
  with block chains, their work, and `ValidChain` as validity. This is the
  consensus part of Core's `FindMostWorkChain` (`validation.cpp:3240-3298`):
  among the candidates none of whose blocks failed, one with the most work.
  Ties are left open, as in `Preferred`; Core breaks them by the order in
  which the node received the blocks, which is local.

  Checked claims:

  * `ChainState.headers_successors`: after a list of blocks, the state's
    headers are theirs, newest first, on top of the old ones.
  * `connectBlocks_eq_some_iff`: the fold of `connectBlock` returns `some s'`
    exactly when every block connects onto the state the ones before it
    produce, and `s'` is the state after them all.
  * `checkValidChain_iff`: the checking function decides `ValidChain`.
  * `BlocksConnect.validHeaderChain`: blocks that connect onto a state whose
    headers form a valid header chain give a state whose headers form one.
  * `ValidChain.validHeaderChain`: the headers of a valid block chain form a
    valid header chain under the header parameters built from the same
    parameters.
  * `ValidChain.of_append`: a nonempty prefix of a valid block chain is
    valid.
  * `ValidChain.blockChainWork_lt`: a valid block chain has strictly more
    work than its prefix without the last block.
  * `ValidChain.totalValue_lt_maxMoney`: under parameters satisfying
    `ChainParams.SubsidyBelowMaxMoney`, the coin set after a valid block
    chain holds at most the halving interval times `periodSubsidySum`, and
    less than `maxMoney`; `ValidChain.totalValue_mainnet_lt_maxMoney` is the
    mainnet bound, 2,099,999,997,690,000 satoshis.
  * `preferredBlockChain_extend`: a valid extension of a preferred block
    chain by one block has more work; once it is a candidate, it is
    preferred and the old chain is not.
  * `PreferredBlockChain.blockChainWork_eq`: two preferred block chains have
    equal work.
  * `PreferredBlockChain.validHeaderChain`: the headers of a preferred block
    chain form a valid header chain.
  * `not_preferredBlockChain_of_lt`, `exists_preferredBlockChain`: the
    reorganization condition, and existence among finitely many
    candidates.
  * `isPreferredBlockChain_iff`: the checking function decides preference
    among the candidates in a list.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-! ## Folding blocks onto a state -/

/-- The state after connecting a list of blocks onto `s` in order. -/
def ChainState.successors (s : ChainState) (blocks : List Block) : ChainState :=
  blocks.foldl ChainState.successor s

/-- After a list of blocks, the state's headers are the blocks' headers,
newest first, on top of the old headers. -/
theorem ChainState.headers_successors :
    ∀ (s : ChainState) (blocks : List Block),
      (s.successors blocks).headers = (blocks.map Block.header).reverse ++ s.headers
  | _, [] => rfl
  | s, b :: blocks => by
    rw [successors, List.foldl_cons, ← successors, headers_successors (s.successor b) blocks]
    simp [ChainState.headers_successor]

/-- Every block of a list connects onto the state the blocks before it
produce from `s`. -/
def BlocksConnect (pow : PowParams) (params : ChainParams) : ChainState → List Block → Prop
  | _, [] => True
  | s, b :: blocks => BlockConnects pow params s b ∧ BlocksConnect pow params (s.successor b) blocks

/-- Connect a list of blocks onto a state in order, failing at the first that
does not connect. -/
def connectBlocks (pow : PowParams) (params : ChainParams) (s : ChainState)
    (blocks : List Block) : Option ChainState :=
  blocks.foldlM (connectBlock pow params) s

/-- The fold of `connectBlock` returns `some s'` exactly when every block
connects onto the state the blocks before it produce, and `s'` is the state
after them all. -/
theorem connectBlocks_eq_some_iff (pow : PowParams) (params : ChainParams) :
    ∀ (s s' : ChainState) (blocks : List Block),
      connectBlocks pow params s blocks = some s' ↔
        BlocksConnect pow params s blocks ∧ s' = s.successors blocks
  | s, s', [] => by
    simp [connectBlocks, BlocksConnect, ChainState.successors, eq_comm]
  | s, s', b :: blocks => by
    unfold connectBlocks
    rw [List.foldlM_cons]
    change Option.bind _ _ = _ ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨next, hnext, hrest⟩
      obtain ⟨hconnects, rfl⟩ := (connectBlock_eq_some_iff pow params s next b).mp hnext
      obtain ⟨hall, rfl⟩ :=
        (connectBlocks_eq_some_iff pow params (s.successor b) s' blocks).mp hrest
      exact ⟨⟨hconnects, hall⟩, rfl⟩
    · rintro ⟨⟨hconnects, hall⟩, rfl⟩
      exact ⟨s.successor b, (connectBlock_eq_some_iff pow params s _ b).mpr ⟨hconnects, rfl⟩,
        (connectBlocks_eq_some_iff pow params (s.successor b) _ blocks).mpr ⟨hall, rfl⟩⟩

/-! ## Valid block chains -/

/-- The headers of a block chain given oldest first, tip-first. -/
def blockChainHeaders (blocks : List Block) : List BlockHeader :=
  (blocks.map Block.header).reverse

/-- The work of a block chain: the chain work of its headers. -/
def blockChainWork (blocks : List Block) : Nat :=
  chainWork (blockChainHeaders blocks)

/-- A list of blocks, oldest first, whose first block has the genesis header
and whose later blocks each connect onto the state the blocks before them
produce from `ChainState.genesis`. -/
def ValidChain (pow : PowParams) (params : ChainParams) : List Block → Prop
  | [] => False
  | genesis :: blocks =>
    genesis.header = params.genesis.header ∧
      BlocksConnect pow params (ChainState.genesis params) blocks

/-- Decide whether a list of blocks is a valid block chain. -/
def checkValidChain (pow : PowParams) (params : ChainParams) : List Block → Bool
  | [] => false
  | genesis :: blocks =>
    decide (genesis.header = params.genesis.header) &&
      (connectBlocks pow params (ChainState.genesis params) blocks).isSome

/-- The checking function accepts exactly the valid block chains. -/
theorem checkValidChain_iff (pow : PowParams) (params : ChainParams) :
    ∀ blocks : List Block, checkValidChain pow params blocks = true ↔ ValidChain pow params blocks
  | [] => by simp [checkValidChain, ValidChain]
  | genesis :: blocks => by
    simp only [checkValidChain, ValidChain, Bool.and_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists, connectBlocks_eq_some_iff]
    exact and_congr_right fun _ => ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-- Validity of a block chain as a checked rule over lists of blocks. -/
def validChainRule (pow : PowParams) (params : ChainParams) : Rule (List Block) where
  Holds := ValidChain pow params
  check := checkValidChain pow params
  check_iff := checkValidChain_iff pow params

/-- Blocks that connect onto a state whose headers form a valid header chain
give a state whose headers form a valid header chain. -/
theorem BlocksConnect.validHeaderChain {pow : PowParams} {params : ChainParams} :
    ∀ {s : ChainState} {blocks : List Block}, BlocksConnect pow params s blocks →
      ValidHeaderChain (headerParams pow params) s.headers →
      ValidHeaderChain (headerParams pow params) (s.successors blocks).headers
  | _, [], _, hv => hv
  | s, b :: blocks, ⟨hconnects, hrest⟩, hv => by
    have hstep : ValidHeaderChain (headerParams pow params) (s.successor b).headers := by
      rw [ChainState.headers_successor]
      obtain ⟨parent, rest, hs⟩ := List.exists_cons_of_ne_nil hv.ne_nil
      rw [hs] at hv ⊢
      have hheader := hconnects.header
      rw [hs] at hheader
      exact ⟨hheader, hv⟩
    exact BlocksConnect.validHeaderChain (s := s.successor b) hrest hstep

/-- The headers of a valid block chain form a valid header chain under the
header parameters built from the same proof-of-work and chain
parameters. -/
theorem ValidChain.validHeaderChain {pow : PowParams} {params : ChainParams} :
    ∀ {blocks : List Block}, ValidChain pow params blocks →
      ValidHeaderChain (headerParams pow params) (blockChainHeaders blocks)
  | [], h => h.elim
  | genesis :: blocks, ⟨hgenesis, hconnects⟩ => by
    have hstart : ValidHeaderChain (headerParams pow params) (ChainState.genesis params).headers :=
      show params.genesis.header = (headerParams pow params).genesis from rfl
    have := hconnects.validHeaderChain hstart
    rw [ChainState.headers_successors] at this
    simpa [blockChainHeaders, ChainState.genesis, hgenesis] using this

/-- Blocks connect onto a state followed by more blocks exactly when the
first blocks connect and the rest connect onto the state they produce. -/
theorem blocksConnect_append_iff {pow : PowParams} {params : ChainParams} :
    ∀ {s : ChainState} {first rest : List Block},
      BlocksConnect pow params s (first ++ rest) ↔
        BlocksConnect pow params s first ∧ BlocksConnect pow params (s.successors first) rest
  | _, [], _ => by simp [BlocksConnect, ChainState.successors]
  | s, b :: first, rest => by
    simp only [List.cons_append, BlocksConnect, blocksConnect_append_iff, and_assoc]
    rfl

/-- A nonempty prefix of a valid block chain is a valid block chain. -/
theorem ValidChain.of_append {pow : PowParams} {params : ChainParams} {first rest : List Block}
    (h : ValidChain pow params (first ++ rest)) (hne : first ≠ []) :
    ValidChain pow params first := by
  obtain ⟨genesis, first, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨h.1, (blocksConnect_append_iff.mp h.2).1⟩

/-- A valid block chain of at least two blocks has strictly more work than
its prefix without the last block. -/
theorem ValidChain.blockChainWork_lt {pow : PowParams} {params : ChainParams}
    {chain : List Block} {b : Block} (h : ValidChain pow params (chain ++ [b]))
    (hne : chain ≠ []) : blockChainWork chain < blockChainWork (chain ++ [b]) := by
  have hv := h.validHeaderChain
  have hheaders : blockChainHeaders (chain ++ [b]) = b.header :: blockChainHeaders chain := by
    simp [blockChainHeaders]
  rw [hheaders] at hv
  obtain ⟨parent, rest, hrest⟩ :
      ∃ parent rest, blockChainHeaders chain = parent :: rest := by
    apply List.exists_cons_of_ne_nil
    simpa [blockChainHeaders] using hne
  rw [hrest] at hv
  unfold blockChainWork
  rw [hheaders, hrest]
  exact hv.chainWork_lt_cons

/-! ## The coin set of a valid block chain -/

/-- After any list of blocks from a state whose coin set holds only spendable
coins, the coin set still holds only spendable coins. From
`ChainState.genesis` this covers the state after every valid block chain. -/
theorem ChainState.filteredOf_successors :
    ∀ {s : ChainState} (blocks : List Block), UtxoSet.FilteredOf s.utxos s.utxos →
      UtxoSet.FilteredOf (s.successors blocks).utxos (s.successors blocks).utxos
  | _, [], h => h
  | s, b :: blocks, h => ChainState.filteredOf_successors (s := s.successor b) blocks
    (ChainState.filteredOf_successor h b)

/-- After blocks that connect onto `s`, the total value of the coin set is at
most its total before them plus the subsidies of the heights `s.height` to
`s.height + n - 1`, for `n` blocks. -/
theorem BlocksConnect.totalValue_successors_le {pow : PowParams}
    {params : ChainParams} :
    ∀ {s : ChainState} {blocks : List Block}, BlocksConnect pow params s blocks →
      (s.successors blocks).utxos.totalValue
        ≤ s.utxos.totalValue + ∑ k ∈ Finset.range blocks.length,
          blockSubsidy params.subsidyHalvingInterval (s.height + k)
  | _, [], _ => by simp [ChainState.successors]
  | s, b :: blocks, ⟨hconnects, hrest⟩ => by
    have hone := hconnects.totalValue_successor_le
    have ih := BlocksConnect.totalValue_successors_le hrest
    rw [ChainState.height_successor] at ih
    change ((s.successor b).successors blocks).utxos.totalValue ≤ _
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift : ∑ k ∈ Finset.range blocks.length,
        blockSubsidy params.subsidyHalvingInterval (s.height + (k + 1))
        = ∑ k ∈ Finset.range blocks.length,
          blockSubsidy params.subsidyHalvingInterval (s.height + 1 + k) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.add_assoc, Nat.add_comm k 1]
    rw [hshift]
    omega

/-- On mainnet, the total value of the coin set after the blocks of any valid
block chain is at most 2,099,999,997,690,000 satoshis, and so below
`maxMoney`. -/
theorem ValidChain.totalValue_mainnet_lt_maxMoney {pow : PowParams} {genesis : Block}
    {blocks : List Block} (h : ValidChain pow ChainParams.mainnet (genesis :: blocks)) :
    ((ChainState.genesis ChainParams.mainnet).successors blocks).utxos.totalValue
        ≤ 2_099_999_997_690_000 ∧
      ((ChainState.genesis ChainParams.mainnet).successors blocks).utxos.totalValue
        < maxMoney := by
  have hbound := h.2.totalValue_successors_le
  have hempty : (ChainState.genesis ChainParams.mainnet).utxos.totalValue = 0 := rfl
  have hheight : (ChainState.genesis ChainParams.mainnet).height = 1 := rfl
  rw [hempty, hheight] at hbound
  have hsplit := Finset.sum_range_add
    (blockSubsidy ChainParams.mainnet.subsidyHalvingInterval) 1 blocks.length
  have htotal := sum_blockSubsidy_mainnet_le (1 + blocks.length)
  have hmax : (2_099_999_997_690_000 : Nat) < maxMoney := by
    rw [maxMoney]; norm_num
  omega

/-- Under parameters whose subsidy schedule pays less than `maxMoney`, the
total value of the coin set after the blocks of any valid block chain is at
most the halving interval times `periodSubsidySum`, and so below
`maxMoney`. -/
theorem ValidChain.totalValue_lt_maxMoney {pow : PowParams} {params : ChainParams}
    {genesis : Block} {blocks : List Block} (h : ValidChain pow params (genesis :: blocks))
    (hparams : params.SubsidyBelowMaxMoney) :
    ((ChainState.genesis params).successors blocks).utxos.totalValue
        ≤ params.subsidyHalvingInterval * periodSubsidySum ∧
      ((ChainState.genesis params).successors blocks).utxos.totalValue < maxMoney := by
  have hbound := h.2.totalValue_successors_le
  have hempty : (ChainState.genesis params).utxos.totalValue = 0 := rfl
  have hheight : (ChainState.genesis params).height = 1 := rfl
  rw [hempty, hheight] at hbound
  have hsplit := Finset.sum_range_add
    (blockSubsidy params.subsidyHalvingInterval) 1 blocks.length
  have htotal := sum_blockSubsidy_lt_maxMoney hparams (1 + blocks.length)
  omega

/-! ## Fork choice -/

/-- `chain` is a candidate, it is a valid block chain, and no valid block
chain among the candidates has more work. -/
def PreferredBlockChain (pow : PowParams) (params : ChainParams)
    (candidates : Set (List Block)) (chain : List Block) : Prop :=
  Preferred blockChainWork (ValidChain pow params) candidates chain

variable {pow : PowParams} {params : ChainParams}

/-- Two preferred block chains have equal work. -/
theorem PreferredBlockChain.blockChainWork_eq {candidates : Set (List Block)}
    {chain₁ chain₂ : List Block} (h₁ : PreferredBlockChain pow params candidates chain₁)
    (h₂ : PreferredBlockChain pow params candidates chain₂) :
    blockChainWork chain₁ = blockChainWork chain₂ :=
  Preferred.work_eq h₁ h₂

/-- The headers of a preferred block chain form a valid header chain. -/
theorem PreferredBlockChain.validHeaderChain {candidates : Set (List Block)}
    {chain : List Block} (h : PreferredBlockChain pow params candidates chain) :
    ValidHeaderChain (headerParams pow params) (blockChainHeaders chain) :=
  h.2.1.validHeaderChain

/-- Extending a preferred block chain of at least one block by one block to a
valid block chain gives a chain with strictly more work; once the extension
is a candidate, the old chain is not preferred and the extension is. -/
theorem preferredBlockChain_extend {candidates : Set (List Block)} {chain : List Block}
    {b : Block} (hpreferred : PreferredBlockChain pow params candidates chain)
    (hvalid : ValidChain pow params (chain ++ [b])) :
    blockChainWork chain < blockChainWork (chain ++ [b]) ∧
      ¬ PreferredBlockChain pow params (insert (chain ++ [b]) candidates) chain ∧
      PreferredBlockChain pow params (insert (chain ++ [b]) candidates) (chain ++ [b]) := by
  have hne : chain ≠ [] := by
    rintro rfl
    exact hpreferred.2.1
  have hlt := hvalid.blockChainWork_lt hne
  refine ⟨hlt, not_preferred_of_lt (Set.mem_insert _ _) hvalid hlt,
    Set.mem_insert _ _, hvalid, fun other hother hv => ?_⟩
  rcases hother with rfl | hother
  · exact le_rfl
  · exact le_trans (hpreferred.2.2 other hother hv) hlt.le

/-- If a valid block chain among the candidates has more work than the
current chain, the current chain is not preferred: a node following it
reorganizes. -/
theorem not_preferredBlockChain_of_lt {candidates : Set (List Block)}
    {current other : List Block} (hmem : other ∈ candidates)
    (hvalid : ValidChain pow params other) (hlt : blockChainWork current < blockChainWork other) :
    ¬ PreferredBlockChain pow params candidates current :=
  not_preferred_of_lt hmem hvalid hlt

/-- A finite set of candidates containing a valid block chain has a preferred
block chain. -/
theorem exists_preferredBlockChain {candidates : Set (List Block)} (hfinite : candidates.Finite)
    (hnonempty : ∃ chain ∈ candidates, ValidChain pow params chain) :
    ∃ chain, PreferredBlockChain pow params candidates chain :=
  exists_preferred hfinite hnonempty

/-- Decide whether `chain` is a preferred block chain among the candidates in
a list. -/
def isPreferredBlockChain (pow : PowParams) (params : ChainParams)
    (candidates : List (List Block)) (chain : List Block) : Bool :=
  isPreferred blockChainWork (validChainRule pow params) candidates chain

/-- The checking function accepts exactly the preferred block chains among
the candidates in the list. -/
theorem isPreferredBlockChain_iff (candidates : List (List Block)) (chain : List Block) :
    isPreferredBlockChain pow params candidates chain = true ↔
      PreferredBlockChain pow params {other | other ∈ candidates} chain :=
  isPreferred_iff blockChainWork (validChainRule pow params) candidates chain

end BtcLean.Consensus
