import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdSigCost

/-!
  # The signature operation costs in btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinCosts`: the loop adds the costs of the transactions, or the function returns a
    RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (maxBlockSigOpsCost)
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start m₁ : Memory}
  {ws hs₀ ks : List (Word × Nat)} {cost depth n : Nat} {p d : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {flags : Flags} {claim : (Nat → Word) → Memory → Prop}

/-- The registers at the head of the loop. -/
structure JoinCostRegs (G : Program) (u : Nat → Word) (d : Word) (len j sum : Nat)
    (p2sh segwit : Prop) [Decidable p2sh] [Decidable segwit] (q : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551368#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The array. -/
  data : q 6 = d
  /-- The number of the next transaction. -/
  index : q 7 = BitVec.ofNat 64 j
  /-- The sum of the costs. -/
  total : q 8 = BitVec.ofNat 64 sum
  /-- The place of the next pointer. -/
  place : q 10 = d + BitVec.ofNat 64 (8 * j)
  /-- The number of transactions. -/
  size : q 11 = BitVec.ofNat 64 len
  /-- The flag for script hashes. -/
  hashes : q 13 = if p2sh then 1#64 else 0#64
  /-- The flag for witnesses. -/
  witness : q 14 = if segwit then 1#64 else 0#64

set_option maxRecDepth 65536 in
/-- The loop goes on with the transaction `j`. Those before have the cost `sum`. -/
theorem leads_joinCosts (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep + 872 ≤ depth) {rest : Nat} (enough : 4 * G.fee ≤ rest)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (view : Shown G.p.readable 8 (u 13, 8))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (rows : Pointers G S (BoxAt G S) d txs) (list : JoinTxs txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (d + BitVec.ofNat 64 (8 * i))))
    (short : ∀ tx ∈ txs, ShortSpends t tx) (r : Nat) :
    ∀ (j sum k : Nat) (q : Nat → Word) (heap : Memory) (new hs : List (Word × Nat)),
    j + r = txs.length → sum ≤ maxBlockSigOpsCost →
    ((txs.drop j).map (sigCost G)).sum + rest ≤ k →
    JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t n m₁
      heap →
    JoinKept u p heap → JoinSetup u d txs.length flags.p2sh flags.witness heap →
    JoinCostRegs G u d txs.length j sum flags.p2sh flags.witness q →
    (∀ q last, JoinError G start ks m₁ q last → ¬t.CostsOk flags (txs.drop j) sum →
      claim q last) →
    (∀ q last new hs k, t.CostsOk flags (txs.drop j) sum → rest ≤ k →
      JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t n m₁
        last → JoinKept u p last → JoinSetup u d txs.length flags.p2sh flags.witness last →
      q 2 = u 2 + 18446744073709551368#64 → q 27 = G.thread → q 6 = d →
      q 11 = BitVec.ofNat 64 txs.length →
      Leads G.p G.lib ⟨0x2f6804#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) →
    Leads G.p G.lib ⟨0x2f675a#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  induction r with
  | zero =>
    intro j sum k q heap new hs eq fits cheap state kept setup regs _ done
    obtain rfl : j = txs.length := by omega
    have state' := state
    obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
      pool, others, far, coins, same, fresh⟩ := state
    obtain ⟨top, thread, at6, at7, at8, at10, at11, at13, at14⟩ := regs
    have still := now.world.still
    rw [List.drop_length] at done cheap
    go_run
    rw [ite_eq_left le_rfl]
    exact done q heap new hs k trivial (by simpa using cheap) state' kept setup top thread at6 at11
  | succ r ih =>
    intro j sum k q heap new hs eq fits cheap state kept setup regs bad done
    have lt : j < txs.length := by omega
    obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
      pool, others, far, coins, same, fresh⟩ := state
    obtain ⟨back, chain, node, block, view_, none, best, hash, map⟩ := kept
    obtain ⟨data, size, hashes, witness, state_⟩ := setup
    obtain ⟨top, thread, at6, at7, at8, at10, at11, at13, at14⟩ := regs
    have away' := away
    delta joinWrites joinHolds at *
    obtain ⟨clear, clear', clear'', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear' clear''
    have still := now.world.still
    have skirts := now.skirts
    obtain ⟨shown, own, box⟩ := rows.at_ lt
    have one := at_bs j lt
    have mem := List.getElem_mem lt
    have small := list.small _ mem
    have few := list.few _ mem
    have first := list.first j lt
    have less := short _ mem
    have limit := list.length
    rw [List.drop_eq_getElem_cons lt] at bad done cheap
    have two : txs[j]? = some txs[j] := List.getElem?_eq_getElem lt
    generalize txs[j] = tx at *
    have next : d + (BitVec.ofNat 64 (8 * j) + 8#64) = d + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [← BitVec.add_assoc] at next
    generalize at_z : d + BitVec.ofNat 64 (8 * j) = z at *
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run
    have flag : (if (BitVec.ofNat 64 j).toNat < 1 then 1#64 else 0#64) =
        if tx.Coinbase then 1#64 else 0#64 := by
      rw [BitVec.toNat_ofNat]
      by_cases yes : tx.Coinbase
      · rw [ite_eq_left yes, first.mp yes]
        rfl
      · rw [ite_eq_right yes, ite_eq_right]
        have := first.not.mp yes
        omega
    rw [flag]
    rw [List.map_cons, List.sum_cons] at cheap
    refine leads_renew now pool others far (leads_sigCost (hs := hs) (n := n) (t := t) (p := p)
      (bs := bs) (txs := txs) (i := j) (tx := tx) (flags := flags) lib gl
      ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ ?ready pool.able
      ?_ ?_ ?_ ?_ ?coins ?_ two small.1 small.2.1 less ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?after
    case coins => exact coins.same lib.maps (pool.same
      (w := [(u 2 + 18446744073709551368#64, 248)]) (by region) (by region))
    case after =>
      go_next v last ⟨renew, others, same', cost_, hs', coins, fresh'⟩
      obtain ⟨pool, far, fresh'⟩ := renew hs' fresh'
      replace same := same_all same same'
      have limit' : maxBlockSigOpsCost = 80000 := rfl
      rw [limit'] at fits
      cases at_ : t.costOf? flags tx with
      | none =>
        rw [at_] at cost_
        change v 11 = ruleErrorTable at cost_
        go_run
        go_return
        exact bad _ _ ⟨by simp only [↓readPut], same, others.fresh start⟩ fun ⟨c, some_, _⟩ => by
          rw [at_] at some_
          cases some_
      | some c =>
        rw [at_] at cost_
        obtain ⟨zero, at10'⟩ := cost_
        have low := CoinTable.cost_small at_ small.1 few less.items
        have kept : JoinKept u p last := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have setup : JoinSetup u d txs.length flags.p2sh flags.witness last := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
          exact state_
        have fresh₂ : ∀ s ∈ hs', Fresh G start last hs₀ s := fun s mem => (fresh' s mem).trace fresh
        have state : JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new
            (k - sigCost G tx) p bs txs hs₀ hs' ks t n m₁ last :=
          ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
            pool, others, far, coins, same, fresh₂⟩
        have bad' (large : 80000 < sum + c) (q : Nat → Word)
            (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread) :
            Leads G.p G.lib ⟨0x2f6786#64, q, last⟩
              (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) :=
          joinError_costs lib gl (by omega) (by omega) frame away' link thread' state kept top
            thread fun q last out => bad q last out fun ⟨c', some_, le, _⟩ => by
              rw [at_] at some_
              cases some_
              rw [limit'] at le
              omega
        have sum_ : (BitVec.ofNat 64 c + BitVec.ofNat 64 sum).toInt = (sum + c : Nat) := by
          rw [← BitVec.ofNat_add, toInt_small (by omega), Nat.add_comm]
        go_run
        rw [sum_, toInt_small (by omega), ite_eq_right (by omega)]
        go_run
        rw [sum_]
        refine leads_branch (fun cover => ?_) fun large => ?_
        · have fits' : sum + c ≤ 80000 := by simp at cover; omega
          go_run 0x222
          refine ih (j + 1) (sum + c) (k - sigCost G tx) _ last new hs' (by omega) fits' (by omega)
            state kept setup ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            (fun q last out no => bad q last out fun ⟨c', some_, _, rest⟩ => no (by
              rw [at_] at some_
              cases some_
              exact rest))
            fun q last new hs k all => done q last new hs k ⟨c, at_, fits', all⟩
          all_goals simp only [↓readPut]
          · rw [BitVec.ofNat_add]
          · rw [← BitVec.ofNat_add, Nat.add_comm]
          · exact next
        · exact bad' (by simp at large; omega) _ (by tx_fact) (by tx_fact)
    case ready =>
      refine now.ready_pool pool ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
    case refine_1 => exact (pool.less (qs := [(u 13, 8)]) (by region)).away
    case refine_4 => simp only [↓readPut, readMemory]
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
