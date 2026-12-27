import BtcLean.Impl.ISA.BlockRules.LockBounds
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdSequenceCall
import BtcLean.Impl.ISA.RV64.Chain.RuleState

/-!
  # The relative lock times in btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinLocks`: the loop goes on if the relative lock times of all transactions are over.
    Otherwise the function returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m₁ : Memory} {ws hs₀ ds₀ ks : List (Word × Nat)} {cost depth : Nat} {p d : Word}
  {bs : List Word} {txs : List Tx} {p2sh segwit run der check : Prop} [Decidable p2sh]
  [Decidable segwit] [Decidable run] [Decidable der] [Decidable check] {h : BlockHeader}
  {l : List BlockHeader} {active : Word → List BlockHeader → Prop} [Decidable (active 2#64 l)]
  {claim : (Nat → Word) → Memory → Prop} {t : CoinTable} {n : Nat}

/-- What the function keeps for the relative lock times: the median time of the blocks before, the
number of transactions and the state of the deployment. -/
structure JoinClock (u : Nat → Word) (len clock : Nat) (m : Memory) : Prop where
  /-- The time has no nanoseconds. -/
  wall : readLE m (u 2 + 18446744073709551480#64) 8 = 0#64
  /-- The seconds. -/
  time : readLE m (u 2 + 18446744073709551472#64) 8 = BitVec.ofNat 64 (clock + epoch)
  /-- The number of transactions. -/
  size : readLE m (u 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 len
  /-- The deployment is active. -/
  state : readLE m (u 2 + 18446744073709551488#64) 8 = 3#64

/-- The registers at the head of the loop. -/
structure JoinLockRegs (G : Program) (u : Nat → Word) (d : Word) (len j : Nat)
    (q : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551368#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The number of the next transaction. -/
  index : q 5 = BitVec.ofNat 64 j
  /-- The place of the next pointer. -/
  place : q 10 = d + BitVec.ofNat 64 (8 * j)
  /-- The number of transactions. -/
  size : q 11 = BitVec.ofNat 64 len

/-- The seconds since 1970. -/
theorem clock_word {clock : Nat} :
    18446744011573954816#64 + BitVec.ofNat 64 (clock + epoch) = BitVec.ofNat 64 clock := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, epoch]
  omega

set_option maxRecDepth 65536 in
/-- The loop goes on with the transaction `j`. -/
theorem leads_joinLocks (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (states : DeploymentStates G S D (u 10) active)
    (deep : D.deep + 224 ≤ depth) (deep' : G.deep + 296 ≤ depth) {rest : Nat}
    (enough : 2 * G.fee ≤ rest)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (view : Shown G.p.readable 8 (u 13, 8))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (chain : ChainAt G S (u 11) (h :: l)) (more : l ≠ []) (low : l.length + 65536 ≤ 2 ^ 31)
    (rows : Pointers G S (BoxAt G S) d txs) (list : JoinTxs txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (d + BitVec.ofNat 64 (8 * i))))
    (known : ∀ tx ∈ txs, ∀ o ∈ spentBy tx, t.Knows l.length o)
    (bad : ∀ q last, RuleError G D start ds₀ ks m₁ q last →
      (¬∀ tx ∈ txs, LockMet l.length (medianTimePast l) (t.lockOf (active 2#64 l) l tx)) →
        claim q last) (r : Nat) :
    ∀ (j k : Nat) (q : Nat → Word) (heap : Memory) (new hs ds : List (Word × Nat)),
      j + r = txs.length → ((txs.drop j).map (lockCost G D)).sum + rest ≤ k →
    RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ ds₀ hs ds ks t n
      m₁ heap →
    JoinKept u p heap → JoinSetup u d txs.length p2sh segwit heap → JoinRules u run der check heap →
    JoinClock u txs.length (medianTimePast l) heap → JoinLockRegs G u d txs.length j q →
    (∀ tx ∈ txs.take j, LockMet l.length (medianTimePast l) (t.lockOf (active 2#64 l) l tx)) →
    (∀ q last new hs ds k,
      (∀ tx ∈ txs, LockMet l.length (medianTimePast l) (t.lockOf (active 2#64 l) l tx)) →
      rest ≤ k →
      RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ ds₀ hs ds ks t
        n m₁ last → JoinKept u p last → JoinSetup u d txs.length p2sh segwit last →
      JoinRules u run der check last → JoinClock u txs.length (medianTimePast l) last →
      q 2 = u 2 + 18446744073709551368#64 → q 27 = G.thread →
      Leads G.p G.lib ⟨0x2f6b2a#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) →
    Leads G.p G.lib ⟨0x2f6a76#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨node_, up, skip, work⟩ := id chain
  have own_ := node_.own
  have shown_ := node_.shown
  have height := node_.height
  have clock_ := medianTime_low l
  generalize clockEq : medianTimePast l = clock at *
  induction r with
  | zero =>
    intro j k q heap new hs ds eq cheap state kept setup rules time regs met done
    obtain rfl : j = txs.length := by omega
    have code := state.code.connect
    obtain ⟨top, thread, at5, at10, at11⟩ := regs
    rw [List.drop_length] at cheap
    rw [List.take_length] at met
    go_run
    rw [ite_eq_left le_rfl]
    exact done q heap new hs ds k met (by simpa using cheap) state kept setup rules time top thread
  | succ r ih =>
    intro j k q heap new hs ds eq cheap state kept setup rules time regs met done
    have lt : j < txs.length := by omega
    have state' := state
    obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
      pool, dpool, others, far, off, coins, holds, same, fresh, dfresh⟩ := state
    obtain ⟨back, chain_, node, block, view_, none, best, hash, map⟩ := kept
    obtain ⟨data, size, hashes, witness, state_⟩ := setup
    obtain ⟨run_, der_, check_⟩ := rules
    obtain ⟨wall, ext, count, on⟩ := time
    obtain ⟨top, thread, at5, at10, at11⟩ := regs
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
    have limit := list.length
    have pos := list.pos _ mem
    have known' := known _ mem
    rw [List.drop_eq_getElem_cons lt, List.map_cons, List.sum_cons] at cheap
    have two : txs[j]? = some txs[j] := List.getElem?_eq_getElem lt
    have after : txs.take (j + 1) = txs.take j ++ [txs[j]] := (List.take_append_getElem lt).symm
    generalize txs[j] = tx at *
    have next : d + (BitVec.ofNat 64 (8 * j) + 8#64) = d + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [← BitVec.add_assoc] at next
    generalize at_z : d + BitVec.ofNat 64 (8 * j) = z at *
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run
    have spent : ¬tx.Coinbase → ∀ o ∈ tx.body.spends, t.Knows l.length o := fun no o mem =>
      known' o (by rw [spentBy, ite_eq_right no]; exact mem)
    have near : ∀ o, t.Knows l.length o → (t.entry o).isSome ∧ t.heightAt o ≤ l.length := by
      rintro o ⟨e, at_, le⟩
      rw [CoinTable.heightAt, at_]
      exact ⟨rfl, le⟩
    have bounds := CoinTable.lockOf_low (t := t) (on := active 2#64 l) (l := l) (tx := tx)
      fun no o mem => by have := (near o (spent no o mem)).2; omega
    refine leads_callLock (hs := hs) (ds := ds) (tx := tx) (t := t) (i := j) (n := n) (p := p) lib
      sort gl states now pool dpool others far off ?code ?coins holds one two small.2.1 pos
      (fun no o mem => near o (spent no o mem)) low chain more ?stores ?link ?top ?thread ?at10
      ?at11 ?at12 ?at13 ?at14 deep deep' ?sub ?use ?inner ?own ?cheap ?args view ?map ?clear ?after
    case code =>
      exact ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩
    case coins => exact coins.same lib.maps (pool.same
      (w := [(u 2 + 18446744073709551368#64, 248)]) (by region) (by region))
    case map => simp only [readMemory]
    case after =>
      go_next v last ⟨others, bytes, pool, coins, stay, ⟨ds', holds, dpool, off, live⟩, error,
        lock, owned⟩
      have kept' : JoinKept u p last := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      have setup' : JoinSetup u d txs.length p2sh segwit last := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory, state_]
      have rules' : JoinRules u run der check last := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [readMemory]
      have time' : JoinClock u txs.length clock last := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      replace fresh := fun s mem => (stay s mem).trace fresh
      replace dfresh := fun s mem => (live s mem).trace dfresh
      replace same := same_all same bytes
      have state' : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new
          (k - lockCost G D tx) p bs txs hs₀ ds₀ hs ds' ks t n m₁ last :=
        ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now, pool,
          dpool, others, far, off, coins, holds, same, fresh, dfresh⟩
      have over (q : Nat → Word) (top : q 2 = u 2 + 18446744073709551368#64)
          (thread : q 27 = G.thread)
          (not : ¬LockMet l.length clock (t.lockOf (active 2#64 l) l tx)) :
          Leads G.p G.lib ⟨0x2f6adc#64, q, last⟩
            (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) :=
        joinError_locks lib gl.coins (by omega) (by omega) frame away' link thread' state'.join
          kept' top thread fun q last error => bad q last
            (error.rules states holds dfresh same (others.fresh start)) fun all => not (all tx mem)
      have time_ := lock.time
      have height_ := lock.height
      go_run
      rw [clock_word, toInt_small (by omega), ofInt_small (by omega) (by omega)]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · exact over _ (by simp only [↓readPut]) (by simp only [↓readPut]) fun met => by
          have := met.2
          omega
      go_run
      rw [signed_height (by omega), toInt_small (by omega), height_,
        ofInt_small (by omega) (by omega)]
      refine leads_branch (fun yes' => ?_) fun no' => ?_
      · go_run 0x53e
        refine ih (j + 1) _ _ last new hs ds' (by omega) (by omega) state' kept' setup' rules' time'
          ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ done
        case refine_6 =>
          rw [after]
          exact fun x one => (List.mem_append.mp one).elim (met x) fun one =>
            List.mem_singleton.mp one ▸ ⟨yes', by omega⟩
        all_goals simp only [↓readPut, BitVec.ofNat_add, next]
      · exact over _ (by simp only [↓readPut]) (by simp only [↓readPut]) fun met => by
          have := met.1
          omega
    all_goals (try go_side)

end BtcLean.Impl.ISA.RV64.Chain
