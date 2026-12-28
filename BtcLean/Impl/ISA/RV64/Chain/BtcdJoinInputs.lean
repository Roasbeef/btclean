import BtcLean.Impl.ISA.RV64.Chain.BtcdInputAll
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinSetup
import BtcLean.Impl.ISA.RV64.Chain.BtcdSigCost
import BtcLean.Impl.ISA.RV64.Chain.ShortConnect

/-!
  # The loop over the transactions of btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinInputs`: for each transaction, the function adds the signature operation cost,
    checks the inputs and connects it to the view. It arrives behind the loop exactly if all
    transactions pass.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start m₁ : Memory}
  {ws hs₀ ks : List (Word × Nat)} {cost depth : Nat} {p d : Word} {bs : List Word}
  {txs : List Tx} {flags : Flags} {h : BlockHeader} {l : List BlockHeader}
  {claim : (Nat → Word) → Memory → Prop}

/-- The loop takes at most this much from the heap. The view has at most `n` keys. -/
def joinInputsCost (G : Program) (V : CoinMapView) : List Tx → Nat → Nat
  | [], _ => 0
  | tx :: txs, n =>
    sigCost G tx + (inputsCost G tx +
      (connectTxCost G V tx n + joinInputsCost G V txs (n + tx.body.outputs.val.length)))

/-- A sum that is too large for a signed number of 64 bits is below its first part. -/
theorem sum_wraps {a b : Nat} (low : a < 2 ^ 63) (small : b ≤ 2100000000000000)
    (high : 2 ^ 63 ≤ a + b) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toInt < (BitVec.ofNat 64 a).toInt := by
  rw [toInt_small low, ← BitVec.ofNat_add, BitVec.toInt_ofNat', Int.bmod]
  omega

set_option maxRecDepth 65536 in
/-- The loop goes on with the transaction `j`. Those before have the signature operation cost
`sum` and the fees `fees`. -/
theorem leads_joinInputs (lib : CoinRuntime G V) (gl : CoinInputs G S) (most : SigOpLimit G S)
    (deep : G.deep + 872 ≤ depth) {rest : Nat} (enough : 4 * G.fee ≤ rest)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551384#64, 232))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (view : Shown G.p.readable 8 (u 13, 8))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (chain : ChainAt G S (u 11) (h :: l))
    (field : Shown G.p.readable 8 (u 10 + 48#64, 8)) (field' : Within S.I (u 10 + 48#64, 8))
    (old : MaturityAt G S (S.data (u 10 + 48#64)))
    (rows : Pointers G S (BoxAt G S) d txs) (list : JoinTxs txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (d + BitVec.ofNat 64 (8 * i)))) (r : Nat) :
    ∀ (j sum fees k n : Nat) (q : Nat → Word) (heap : Memory) (new hs : List (Word × Nat))
      (t : CoinTable), j + r = txs.length → sum ≤ maxBlockSigOpsCost → fees < 2 ^ 63 →
    joinInputsCost G V (txs.drop j) n + rest ≤ k → (∀ tx ∈ txs, ShortSpends t tx) →
    JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t n m₁
      heap →
    JoinKept u p heap → JoinSetup u d txs.length flags heap →
    JoinLoopRegs G u d txs.length j sum fees flags q →
    (∀ q last, JoinError G start ks m₁ q last →
      (¬∃ t' fees', CoinTable.Joins flags l.length t (txs.drop j) sum fees t' fees') →
        claim q last) →
    (∀ q last new hs k n t' fees', CoinTable.Joins flags l.length t (txs.drop j) sum fees t' fees' →
      fees' < 2 ^ 63 → rest ≤ k →
      JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t' n m₁
        last → JoinKept u p last → JoinSetup u d txs.length flags last →
      q 2 = u 2 + 18446744073709551384#64 → q 27 = G.thread → q 6 = d →
      q 7 = BitVec.ofNat 64 fees' → q 11 = BitVec.ofNat 64 txs.length →
      Leads G.p G.lib ⟨0x2fc3da#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) →
    Leads G.p G.lib ⟨0x2fc2a4#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨node_, up, skip, work⟩ := id chain
  have own_ := node_.own
  have shown_ := node_.shown
  have height := node_.height
  have low := node_.low
  induction r with
  | zero =>
    intro j sum fees k n q heap new hs t eq fits paid cheap short state kept setup regs _ done
    obtain rfl : j = txs.length := by omega
    have state' := state
    obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
      flagsCode, indexes, views⟩, now, pool, others, far, coins, same, fresh⟩ := state
    obtain ⟨top, thread, at8, at9, at7, at6, at10, at11, at13, at14⟩ := regs
    have still := now.world.still
    rw [List.drop_length] at done cheap
    go_run
    rw [ite_eq_left le_rfl]
    exact done q heap new hs k n t fees ⟨rfl, rfl⟩ paid (by simpa [joinInputsCost] using cheap)
      state' kept setup top thread at6 at7 at11
  | succ r ih =>
    intro j sum fees k n q heap new hs t eq fits paid cheap short state kept setup regs bad done
    have lt : j < txs.length := by omega
    obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
      flagsCode, indexes, views⟩, now, pool, others, far, coins, same, fresh⟩ := state
    obtain ⟨back, chain_, node, block, view_, none, best, hash, map⟩ := kept
    obtain ⟨data, size, word, hashes, witness⟩ := setup
    obtain ⟨top, thread, at8, at9, at7, at6, at10, at11, at13, at14⟩ := regs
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
    have limit := list.length
    have pos := list.pos _ mem
    have sums := list.sums _ mem
    have less := short _ mem
    rw [List.drop_eq_getElem_cons lt] at bad done cheap
    have two : txs[j]? = some txs[j] := List.getElem?_eq_getElem lt
    generalize txs[j] = tx at *
    have next : d + (BitVec.ofNat 64 (8 * j) + 8#64) = d + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [← BitVec.add_assoc] at next
    generalize at_z : d + BitVec.ofNat 64 (8 * j) = z at *
    rw [joinInputsCost] at cheap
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
    refine leads_renew now pool others far (leads_sigCost (hs := hs) (n := n) (t := t) (p := p)
      (bs := bs) (txs := txs) (i := j) (tx := tx) (flags := flags) lib gl
      ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ ?ready pool.able
      ?_ ?_ ?_ ?_ ?coins ?_ two small.1 small.2.1 less ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?after
    case coins => exact coins.same lib.maps (pool.same
      (w := [(u 2 + 18446744073709551384#64, 232)]) (by region) (by region))
    case after =>
      go_next v last ⟨renew, others, same', cost_, hs', coins, fresh'⟩
      obtain ⟨pool, far, fresh'⟩ := renew hs' fresh'
      replace same := same_all same same'
      have fresh₂ : ∀ s ∈ hs', Fresh G start last hs₀ s := fun s mem => (fresh' s mem).trace fresh
      have limit' : maxBlockSigOpsCost = 80000 := rfl
      rw [limit'] at fits
      cases at_ : t.costOf? flags tx with
      | none =>
        rw [at_] at cost_
        change v 11 = ruleErrorTable at cost_
        go_run
        go_return
        exact bad _ _ ⟨by simp only [↓readPut], same, others.fresh start⟩
          fun ⟨_, _, c, some_, _⟩ => by
            rw [at_] at some_
            cases some_
      | some c =>
        rw [at_] at cost_
        obtain ⟨zero, at10'⟩ := cost_
        have low := CoinTable.cost_small at_ small.1 few less.items
        have kept' : JoinKept u p last := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have setup' : JoinSetup u d txs.length flags last := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [readMemory]
        have state : JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new
            (k - sigCost G tx) p bs txs hs₀ hs' ks t n m₁ last :=
          ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
            flagsCode, indexes, views⟩, now, pool, others, far, coins, same, fresh₂⟩
        have over (large : 80000 < sum + c) (q : Nat → Word)
            (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread) :
            Leads G.p G.lib ⟨0x2fc35c#64, q, last⟩
              (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) :=
          joinError_costs lib gl most (by omega) (by omega) frame away' link thread' state kept'
            top thread fun q last out => bad q last out fun ⟨_, _, c', some_, le, _⟩ => by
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
        refine leads_branch (fun large => ?_) fun cover => ?_
        · exact over (by simp at large; omega) _ (by tx_fact) (by tx_fact)
        have fits' : sum + c ≤ 80000 := by simp at cover; omega
        clear over state
        go_run
        rw [signed_height (by omega)]
        refine leads_renew now pool others far (leads_checkInputs (hs := hs') (n := n) (t := t)
          (p := p) (bs := bs) (txs := txs) (i := j) (tx := tx) (height := l.length) lib gl
          ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ ?ready₂ pool.able
          ?_ ?_ ?_ ?_ ?coins₂ ?_ two small.1 small.2.1 pos sums ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
          ?after₂
        case coins₂ => exact coins.same lib.maps (pool.same
          (w := [(u 2 + 18446744073709551384#64, 232)]) (by region) (by region))
        case after₂ =>
          go_next v₂ heap₂ ⟨renew, others, same', verdict, fee_, hs'', coins, fresh'⟩
          obtain ⟨pool, far, fresh'⟩ := renew hs'' fresh'
          replace same := same_all same same'
          replace fresh₂ := fun s mem => (fresh' s mem).trace fresh₂
          by_cases pays : t.Pays l.length tx
          swap
          · replace verdict := verdict.2 pays
            go_run
            go_return
            exact bad _ _ ⟨by simp only [↓readPut], same, others.fresh start⟩
              fun ⟨_, _, _, _, _, pays', _⟩ => pays pays'
          obtain ⟨at10'', -⟩ := fee_ pays
          replace verdict := verdict.1 pays
          have least := pays.fee_low
          change v₂ 10 = BitVec.ofNat 64 (t.feeOf l.length tx) at at10''
          have money : Consensus.maxMoney = 2100000000000000 := by decide
          rw [money] at least
          have kept'' : JoinKept u p heap₂ := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
          have setup'' : JoinSetup u d txs.length flags heap₂ := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              simp only [readMemory]
          go_run
          by_cases small' : fees + t.feeOf l.length tx < 2 ^ 63
          swap
          · rw [ite_eq_left (sum_wraps paid least (by omega))]
            refine joinError_fees lib gl (by omega) (by omega) frame away' link thread'
              ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
                flagsCode, indexes, views⟩, now, pool, others, far, coins, same, fresh₂⟩
              kept'' ?_ ?_
              fun q last error => bad q last error fun ⟨_, _, _, _, _, _, fits, _⟩ => small' fits
            all_goals simp only [↓readPut]
          rw [ite_eq_right (by
            rw [← BitVec.ofNat_add, toInt_small (by omega), toInt_small (by omega)]; omega)]
          go_run
          refine leads_callConnect (i := j) (tx := tx) (height := l.length) (n := n) (t := t)
            (c := []) (p := p) (h := 0#64) (v := u 13) (e := 0) (zs := []) (hs := hs'') lib gl
            now (by simpa using pool) others ?off ?far ?code ?coins ?spent one two small.1 small.2.1
            small.2.2.1 small.2.2.2 (by omega) ?stores ?link ?top ?thread ?at10 ?at11 ?at_ ?at13
            (by omega) ?sub ?use ?inner ?own ?cheap ?args view ?map ?clear ?next
          case off => simpa using far
          case far => exact fun _ _ => away_nil
          case code => exact ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
          case coins => exact coins.same lib.maps (pool.same
            (w := [(u 2 + 18446744073709551384#64, 232)]) (by region) (by region))
          case at_ =>
            simp only [↓readPut]
            exact signed_height (by omega)
          case map => simp only [readMemory]
          case spent => exact .inl ⟨rfl, rfl⟩
          case next =>
            go_next v₃ heap₃ ⟨others, bytes, hs₃, t', c', coins, -, pool, far, fresh', -, result⟩
            rw [List.append_nil] at pool far fresh'
            replace fresh₂ := fun s mem => (fresh' s mem).trace (by simpa using fresh₂)
            replace same := same_all same bytes
            have kept''' : JoinKept u p heap₃ := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
            have setup''' : JoinSetup u d txs.length flags heap₃ := by
              refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
                simp only [readMemory]
            obtain ⟨x, step⟩ := Option.isSome_iff_exists.mp (CoinTable.connect_some pays)
            rw [step] at result
            obtain ⟨at10₃, at11₃, rfl, -⟩ := result
            go_run 0x1d4
            refine ih (j + 1) (sum + c) (fees + t.feeOf l.length tx) _ _ _ heap₃ new hs₃ x.1
              (by omega) (by omega) small' (by omega)
              (fun tx' mem' => (short tx' mem').connect small step)
              ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
                flagsCode, indexes, views⟩, now, pool, others, far, coins, same, fresh₂⟩
              kept''' setup'''
              ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              (fun q last error no => bad q last error fun
                ⟨t'', fees'', c₂, cost₂, le₂, pays₂, fits₂, y, at_y, joins⟩ => no ?_)
              fun q last new hs k n t'' fees'' joins => done q last new hs k n t'' fees''
                ⟨c, at_, fits', pays, small', x, step, joins⟩
            case refine_11 =>
              cases at_.symm.trans cost₂
              cases step.symm.trans at_y
              exact ⟨t'', fees'', joins⟩
            all_goals simp only [↓readPut, BitVec.ofNat_add, next, BitVec.add_comm]
          all_goals (try go_side)
        case ready₂ =>
          refine now.ready_pool pool ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
        case refine_1 => exact (pool.less (qs := [(u 13, 8)]) (by region)).away
        case refine_4 => simp only [↓readPut, readMemory]
        all_goals (try go_side)
    case ready =>
      refine now.ready_pool pool ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
    case refine_1 => exact (pool.less (qs := [(u 13, 8)]) (by region)).away
    case refine_4 => simp only [↓readPut, readMemory]
    all_goals (try go_side)

end BtcLean.Impl.ISA.RV64.Chain
