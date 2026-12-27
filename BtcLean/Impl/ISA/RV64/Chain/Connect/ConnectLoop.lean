import BtcLean.Impl.ISA.RV64.Chain.Connect.ConnectStart
import BtcLean.Impl.ISA.RV64.Chain.Connect.LoopSite
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunLoop

/-!
# `ConnectBlock` from its entry to the end of the loop

Checked claims:

* `RunState.ready`: the block and the state for the verdict survive the loop.
* `connectLoop`: the function rejects the block in front of its loop, or it rejects a transaction,
  or it reaches the end of the loop. It reaches the end exactly if the block passes `CheckBlock`,
  BIP30, and the rules for its transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext TxsPass bip30Rule blockFees
  blockSigOpCost)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (coreSigOpCost)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {a cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {coins : UtxoSet} {i cost fees spent len total after next : Nat}
  {m mid heap : Memory} {C : ConnectContext} {o : RunOwn}

/-- What `ConnectBlock` needs from the program. -/
structure ConnectTools (B : BestView V) (K : ScriptCaches p H) (lib : Library) (cell : Word)
    (r : Nat → Word) (C : ConnectContext) (m : Memory) : Prop where
  /-- The guard for the stack and the byte functions. -/
  host : Host p lib cell m
  /-- The code of `ConnectBlock`. -/
  code : Linked p CoreConnectRV64.image m
  /-- The code for coins. -/
  coins : Linked p CoreCoinsRV64.image m
  /-- The code for hashes of headers. -/
  headers : HeaderCode p m
  /-- The code for the block index. -/
  links : Linked p CoreLinksRV64.image m
  /-- The code for the vector of heights. -/
  grows : Linked p CoreHeightsRV64.image m
  /-- The functions in front of the loop. -/
  early : EarlyTools B lib m
  /-- `CheckTxInputs`. -/
  inputs : ChecksInputs V lib m
  /-- `AccessCoin`. -/
  access : AccessesCoins V lib m
  /-- `CheckInputScripts`. -/
  scripts : ChecksScripts V K lib C.flags m
  /-- `AddCoin`. -/
  add : AddsCoins V lib m
  /-- `SpendCoin`. -/
  spend : SpendsCoins V lib m
  /-- The object with the caches for scripts. -/
  place : readLE m (r 10 + 80#64) 8 + 2656#64 = K.place
  /-- The constant for an empty witness exists. -/
  built : Built p lib emptyWitnessGuard m

/-- The functions of the loop. The function leaves the other objects alone there. -/
theorem ConnectTools.run (tools : ConnectTools B K lib cell r C m) {S : List (Word × Nat)}
    (gaps : ∀ q ∈ S, ∀ k ∈ K.ranges, Apart q k) (mid : Memory) :
    RunTools V (K.wide S mid) lib r C m where
  cover := tools.early.cover
  moves := tools.early.moves
  inputs := tools.inputs
  access := tools.access
  scripts := ChecksScripts.wide tools.scripts tools.host.keep gaps mid
  add := tools.add
  spend := tools.spend
  place := tools.place

/-- The block and the state for the verdict survive the loop. -/
theorem RunState.ready
    (now : RunState V lib cell r C (K.wide (connectOutside r n) mid) F m a i cost fees coins spent
      F' o len u heap) (ready : BlockReady p H pow b (r 11) (r 12) c mid) :
    BlockReady p H pow b (r 11) (r 12) c heap := by
  obtain ⟨-, same, copies⟩ := now.caches
  have mine {z : Word × Nat} (mem : z ∈ connectOutside r n) : H.Owned heap z.1 z.2 :=
    now.memory.over.mine z (.tail _ (List.mem_append_right _ mem))
  exact ready.after same (copies _ flags_outside) (copies _ verdict_outside) (mine flags_outside)
    (mine verdict_outside)

/-- The function has rejected a transaction. -/
def BadRun (_ : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (total : Nat) (out : State) : Prop :=
  ∃ mid, BlockReady p H pow b (r 11) (r 12) c out.mem ∧ RunRefused V lib cell r (mainContext s b)
    (K.wide (connectOutside r n) mid) F m total out

/-- The function is at the end of the loop. The coins that the block spends are `spent`. -/
def AfterLoop (_ : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (total after : Nat) (spent : List (List Coin)) (out : State) : Prop :=
  out.pc = coreRV64ConnectBlockBase + 2656#64 ∧ ∃ mid,
    BlockReady p H pow b (r 11) (r 12) c out.mem ∧
      RoundState V lib cell r (mainContext s b) (K.wide (connectOutside r n) mid) F m total
        b.txs.val.length b.txs.val.length
        (blockSigOpCost (coreSigOpCost (mainContext s b).flags) spent b.txs.val)
        (blockFees spent b.txs.val) (s.utxos.applyTxsCore s.height b.txs.val) after spent.tail
        out.regs out.mem

/-- The facts about the transactions that the proof takes from the state in front of the block. The
loop has the room `left`. -/
structure BlockFit (V : CoinView p H) (K : ScriptCaches p H) (s : ChainState) (b : BtcLean.Block)
    (left after : Nat) : Prop where
  /-- The set has no coin with the outpoint of a coinbase input. -/
  null : s.utxos.lookup OutPoint.null = none
  /-- The room for the coinbase and the conditions for the other transactions. -/
  steps : ∀ tx txs, b.txs.val = tx :: txs → ∃ next,
    totalRoom V [] tx + updateRoom V tx + next ≤ left ∧
      StepsFit V K (mainContext s b) after next
        (s.utxos.applyCore (tx.blockProvenance s.height) tx.body) txs

/-- The function reaches the end of the loop exactly if the rules in front of the coinbase amount
hold. -/
theorem connectLoop {left : Nat} (tools : ConnectTools B K lib cell r (mainContext s b) m)
    (site : ConnectSite B K r pow s b e rest n c t F m) (weight : b.WeightWithinLimit)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : startRoom V b + left ≤ total)
    (fit : BlockFit V K s b left after) :
    Leads p lib ⟨coreRV64ConnectBlockBase, r, m⟩ fun out =>
      (∃ spent, TxsPass (mainContext s b) s.utxos 0 0 b.txs.val spent ∧
          CheckBlock.Wanted pow b (checkAsk r) ∧
            (bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b) ∧
              AfterLoop site lib cell total after spent out) ∨
        (BadRun site lib cell total out ∧
            ¬∃ spent, TxsPass (mainContext s b) s.utxos 0 0 b.txs.val spent) ∨
          BadBlock site lib cell out ∨
            EarlyAt site lib cell none 1032#64 (startRoom V b) []
                (EarlyHeld r c b.header.hash) out ∧
              ¬(bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b) := by
  refine (connectStart tools.host tools.code tools.coins tools.headers tools.links tools.grows
    tools.early site all (by omega)).bind ?_
  rintro ⟨pc, u, heap⟩ (⟨⟨v, F', D, U, ⟨rfl, u14, begin⟩, ready, state⟩, wanted, holds⟩ | bad | bad)
  · obtain ⟨some, -⟩ := checked_count wanted.2.2
    obtain ⟨-, first, later, -, -⟩ := (Consensus.checkBlockRule_check_iff b).mp wanted.2.2
    have loop := site.loop wanted.2.2 weight tools.built
    obtain ⟨tx, txs, list⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp some)
    obtain ⟨next, room, steps⟩ := fit.steps tx txs list
    unfold AfterLoop
    dsimp only at u14 begin ready state
    unfold Block.FirstIsCoinbase at first
    unfold Block.NoLaterCoinbase at later
    rw [list] at first later loop state ⊢
    have start : u 14 = readLE m (r 11 + 80#64) 8 := u14.trans (begin.symm.trans
      (site.ready.txs.header.first state.memory.over.same 8 (by decide)))
    have none : ∀ o ∈ tx.body.spends, s.utxos.lookup o = Option.none := fun o mem => by
      change tx.Coinbase at first
      unfold Tx.Coinbase at first
      split at first
      · rename_i input inputs
        simp only [TxBody.spends, inputs, List.map_cons, List.map_nil, List.mem_singleton] at mem
        rw [mem, first]
        exact fit.null
      · exact first.elim
    refine (runLoop (tools.run (fun q mem => (site.gaps q mem).2) heap) loop first later none all
      room steps.wide ⟨Nat.zero_le _, Nat.zero_le _, _, _, F', _, _, state, few, rfl, rfl, rfl⟩
      start).mono ?_
    rintro out (⟨bad, wrong⟩ | ⟨spent, pass, at_, now⟩)
    · refine .inr (.inl ⟨⟨heap, ?_, bad⟩, wrong⟩)
      obtain ⟨fault, -, a, i, cost, fees, coins, used, F', o, len, -, now, -⟩ := bad
      exact now.ready ready
    · refine .inl ⟨spent, pass, wanted, holds, at_, heap, ?_, ?_⟩
      · obtain ⟨-, -, a, used, F', o, len, now, -⟩ := now
        exact now.ready ready
      · rw [Nat.zero_add, Nat.zero_add] at now
        exact now
  · exact .done (.inr (.inr (.inl bad)))
  · exact .done (.inr (.inr (.inr bad)))

end BtcLean.Impl.ISA.RV64.Chain
