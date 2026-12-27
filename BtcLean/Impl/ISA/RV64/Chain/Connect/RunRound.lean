import BtcLean.Consensus.TxConnects
import BtcLean.Impl.ISA.RV64.Chain.Connect.RoundFit
import BtcLean.Impl.ISA.RV64.Chain.Connect.RoundState
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunCost
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunDrop
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunHead
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunInputs
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunLocks
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunMint
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunNext
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunReads
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunScripts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSpend
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunTest
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunTools

/-!
# One round of the loop in `ConnectBlock`

Checked claims:

* `runRound`: for a transaction that is not a coinbase, the function reaches the code for a
  rejection only if a check of `TxConnects` fails. Else all checks hold, and the function has
  applied the transaction to the view.
* `runFirst`: the same for the coinbase of a block, which is the first transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext TxConnects loopFee)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F : List (Word × Nat)} {coins : UtxoSet} {total left after i fees cost : Nat} {txs : List Tx}
  {made : List (List Coin)} {e : Word × BlockHeader} {rest : Branch} {m heap : Memory}

/-- The round for a transaction that is not a coinbase. -/
theorem runRound (tools : RunTools V K lib r C m) (site : RunSite p lib r C txs e rest b m)
    (lt : i < txs.length) (plain : ¬txs[i].Coinbase) (first : made.length + 1 = i)
    (all : ∃ k, V.room (r 14) m (k + total)) (check : checkRoom V txs[i] ≤ left)
    (fits : ∀ spends, txs[i].inputCoins? coins = some spends →
      ∃ after, RoundFit V K C coins txs[i] spends left after)
    (now : RoundState V lib cell r C K F m total txs.length i cost fees coins left made u heap)
    (u14 : u 14 = b) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1810#64, u, heap⟩ fun t =>
      RunRefused V lib cell r C K F m total t ∧
          ¬(∃ spends, TxConnects C coins fees cost txs[i] spends) ∨
        ∃ spends, TxConnects C coins fees cost txs[i] spends ∧
          t.pc = (if i + 1 < txs.length then coreRV64ConnectBlockBase + 1810#64
            else coreRV64ConnectBlockBase + 2656#64) ∧ t.regs 14 = b ∧
            ∀ after, RoundFit V K C coins txs[i] spends left after →
              RoundState V lib cell r C K F m total txs.length (i + 1)
                (cost + txs[i].sigOpCost C.flags spends) (fees + loopFee spends txs[i])
                (coins.applyCore (txs[i].blockProvenance C.height) txs[i].body) after
                (made ++ [spends]) t.regs t.mem := by
  obtain ⟨few, under, a₀, used, F', o, len, now, enough, count, spent, rows⟩ := now
  have fit := site.fits _ (List.getElem_mem lt)
  have size : o.rows.length = made.length := by rw [← rows, List.length_map]
  refine (runHead site lt now u14).bind ?_
  rintro ⟨pc, u, heap⟩ ⟨a, object, now, ⟨rfl, -⟩ | ⟨-, mined⟩⟩
  rotate_left
  · exact absurd mined plain
  -- The transaction does not move, and it does not change.
  have stored : TxAt p a txs[i] m := object.frozen fun x no => (now.memory.over.same x no).symm
  generalize txs[i] = tx at fit plain check fits object stored ⊢
  refine (runInputs tools.inputs site fit plain object all (by omega) under now).bind ?_
  rintro ⟨pc, v, heap⟩ (⟨refused, wrong⟩ | ⟨spends, F'', found, valid, fees', rfl, v16, state, now⟩)
  · exact .done (.inl ⟨refused, fun ⟨spends, one⟩ =>
      wrong spends one.found (one.inputs plain) one.fees⟩)
  obtain ⟨after, low, covers, fresh, room⟩ := fits spends found
  unfold roundRoom at room
  have only {spends'} (one : TxConnects C coins fees cost tx spends') : spends' = spends :=
    Option.some.inj (one.found.symm.trans found)
  have length : spends.length = tx.body.inputs.val.length := by
    rw [Tx.inputCoins?, ite_eq_right plain, Tx.spentCoins?_eq_some_iff] at found
    simpa [TxBody.spends] using found.length_eq.symm
  refine (runHeights tools.cover tools.moves site fit (stored.frozen now.memory.over.same) all
    (by omega) state v16 now).bind ?_
  rintro ⟨pc, v, heap⟩ ⟨rfl, v11, v13, state, s, n, now⟩
  rw [← length] at now
  refine (runReads tools.access site fit plain found (stored.frozen now.memory.over.same) all
    (by omega) v11 v13 state now).bind ?_
  rintro ⟨pc, v, heap⟩ ⟨rfl, object, -, state, cells, F'', now⟩
  rw [← length] at cells
  have few₁ : used + checkRoom V tx + heightRoom tx + tx.body.inputs.val.length * V.cost ≤
      total := by omega
  have next : o.rows.length + 1 = i := by omega
  have small : o.count < 2 ^ 31 := by rw [count]; exact site.few
  have few₂ : used + checkRoom V tx + heightRoom tx + tx.body.inputs.val.length * V.cost +
      totalRoom V spends tx + K.need tx spends ≤ total := by omega
  refine (runLocks tools.moves site object length low few₁ state cells now).bind ?_
  rintro ⟨pc, v, heap⟩ (⟨refused, wrong⟩ | ⟨locks, rfl, state, now⟩)
  · exact .done (.inl ⟨refused, fun ⟨spends', one⟩ => wrong (only one ▸ one.locks plain)⟩)
  refine (runDrops tools.cover site state now).bind ?_
  rintro ⟨pc, v, heap⟩ ⟨rfl, now⟩
  refine (runCost tools.cover tools.access site fit (stored.frozen now.memory.over.same) found all
    (by omega) few now).bind ?_
  rintro ⟨pc, v, heap⟩ (⟨refused, wrong⟩ | ⟨cost', rfl, F'', now⟩)
  · exact .done (.inl ⟨refused, fun ⟨spends', one⟩ => wrong (only one ▸ one.cost)⟩)
  refine (runTest fit (stored.frozen now.memory.over.same) now).bind ?_
  rintro ⟨pc, v, heap⟩ ⟨rfl, now, ⟨rfl, -⟩ | ⟨-, mined⟩⟩
  rotate_left
  · exact absurd mined plain
  refine (runScripts tools.cover tools.scripts site fit (stored.frozen now.memory.over.same) plain
    found covers tools.place all few₂ (by exact spent) (count ▸ lt) now).bind ?_
  rintro ⟨pc, w, heap⟩ (⟨refused, wrong⟩ | ⟨scripts, rfl, F'', G, v, same, now⟩)
  · exact .done (.inl ⟨refused, fun ⟨spends', one⟩ => wrong (only one ▸ one.scripts plain)⟩)
  refine (runSpend tools.cover tools.add tools.spend site fit (stored.frozen now.memory.over.same)
    plain found fresh all (by omega) (by exact next) (count ▸ lt) (by exact small) same now).bind ?_
  rintro ⟨pc, w, heap⟩ ⟨rfl, same, none1, none2, F'', row, entry, now⟩
  refine (runNext site lt same none1 none2 now).mono ?_
  rintro ⟨pc, w, heap⟩ ⟨rfl, u14, now⟩
  refine .inr ⟨spends, ⟨found, fun _ => valid, fees', fun _ => locks, cost', fun _ => scripts⟩, rfl,
    u14, fun after fit => ⟨cost', fees', _, _, _, _, _, now, ?_, count, ?_, ?_⟩⟩
  · have := fit.room
    unfold roundRoom at this
    omega
  · rw [List.length_append, spent]
    rfl
  · rw [List.map_append, rows, List.map_singleton, entry]

/-- The round for the coinbase. -/
theorem runFirst (tools : RunTools V K lib r C m) (site : RunSite p lib r C txs e rest b m)
    (lt : 0 < txs.length) (mined : txs[0].Coinbase)
    (none : ∀ o ∈ txs[0].body.spends, coins.lookup o = Option.none)
    (all : ∃ k, V.room (r 14) m (k + total))
    (room : totalRoom V [] txs[0] + updateRoom V txs[0] + after ≤ left)
    (now : RoundState V lib cell r C K F m total txs.length 0 cost fees coins left made u heap)
    (u14 : u 14 = b) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1810#64, u, heap⟩ fun t =>
      RunRefused V lib cell r C K F m total t ∧
          ¬(∃ spends, TxConnects C coins fees cost txs[0] spends) ∨
        TxConnects C coins fees cost txs[0] [] ∧
          t.pc = (if 1 < txs.length then coreRV64ConnectBlockBase + 1810#64
            else coreRV64ConnectBlockBase + 2656#64) ∧ t.regs 14 = b ∧
            RoundState V lib cell r C K F m total txs.length 1
              (cost + txs[0].sigOpCost C.flags []) (fees + loopFee [] txs[0])
              (coins.applyCore (txs[0].blockProvenance C.height) txs[0].body) after made
              t.regs t.mem := by
  obtain ⟨few, under, a₀, used, F', o, len, now, enough, count, spent, rows⟩ := now
  have fit := site.fits _ (List.getElem_mem lt)
  refine (runHead site lt now u14).bind ?_
  rintro ⟨pc, u, heap⟩ ⟨a, object, now, ⟨-, plain⟩ | ⟨rfl, -⟩⟩
  · exact absurd mined plain
  have stored : TxAt p a txs[0] m := object.frozen fun x no => (now.memory.over.same x no).symm
  generalize txs[0] = tx at fit mined none room object stored ⊢
  have found : tx.inputCoins? coins = some [] := by rw [Tx.inputCoins?, ite_eq_left mined]
  have only {spends} (one : TxConnects C coins fees cost tx spends) : spends = [] :=
    Option.some.inj (one.found.symm.trans found)
  have free : loopFee [] tx = 0 := by rw [loopFee, ite_eq_left mined]
  refine (runCost tools.cover tools.access site fit object found all (by omega) few now).bind ?_
  rintro ⟨pc, v, heap⟩ (⟨refused, wrong⟩ | ⟨cost', rfl, F'', now⟩)
  · exact .done (.inl ⟨refused, fun ⟨spends', one⟩ => wrong (only one ▸ one.cost)⟩)
  refine (runTest fit (stored.frozen now.memory.over.same) now).bind ?_
  rintro ⟨pc, v, heap⟩ ⟨rfl, now, ⟨-, plain⟩ | ⟨rfl, -⟩⟩
  · exact absurd mined plain
  replace now := now.unscripted (by omega)
  refine (runMint tools.cover tools.add tools.spend site fit (stored.frozen now.memory.over.same)
    mined none all (by omega) (fun _ _ => rfl) now).bind ?_
  rintro ⟨pc, w, heap⟩ ⟨rfl, same, none1, none2, F'', now⟩
  refine (runNext site lt same none1 none2 now).mono ?_
  rintro ⟨pc, w, heap⟩ ⟨rfl, u14, now⟩
  refine .inr ⟨⟨found, fun plain => absurd mined plain, by rwa [free], fun plain =>
    absurd mined plain, cost', fun plain => absurd mined plain⟩, rfl, u14, ?_⟩
  rw [free, Nat.add_zero]
  refine ⟨cost', under, _, _, _, _, _, now, by omega, count, ?_, rows⟩
  rw [List.length_append, spent]
  rfl

end BtcLean.Impl.ISA.RV64.Chain
