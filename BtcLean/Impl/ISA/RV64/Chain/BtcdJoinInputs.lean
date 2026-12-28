import BtcLean.Impl.ISA.RV64.Chain.BtcdInputAll
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinErrors

/-!
  # The inputs and the fees in btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinInputs`: the loop checks the inputs of each transaction, adds the fee and connects
    the transaction to the view, or the function returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start m₁ : Memory}
  {ws hs₀ ks : List (Word × Nat)} {cost depth : Nat} {p d : Word} {bs : List Word}
  {txs : List Tx} {p2sh segwit : Prop} [Decidable p2sh] [Decidable segwit]
  {h : BlockHeader} {l : List BlockHeader} {claim : (Nat → Word) → Memory → Prop}

/-- The loop takes at most this much from the heap. The view has at most `n` keys. -/
def joinInputsCost (G : Program) (V : CoinMapView) : List Tx → Nat → Nat
  | [], _ => 0
  | tx :: txs, n =>
    inputsCost G tx +
      (connectTxCost G V tx n + joinInputsCost G V txs (n + tx.body.outputs.val.length))

/-- The registers at the head of the loop. -/
structure JoinInputRegs (G : Program) (u : Nat → Word) (d : Word) (len j fees : Nat)
    (q : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551368#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The place of the next pointer. -/
  place : q 6 = d + BitVec.ofNat 64 (8 * j)
  /-- The array. -/
  data : q 7 = d
  /-- The sum of the fees. -/
  total : q 8 = BitVec.ofNat 64 fees
  /-- The number of the next transaction. -/
  index : q 9 = BitVec.ofNat 64 j
  /-- The number of transactions. -/
  size : q 11 = BitVec.ofNat 64 len

/-- A sum that is too large for a signed number of 64 bits is below its first part. -/
theorem sum_wraps {a b : Nat} (low : a < 2 ^ 63) (small : b ≤ 2100000000000000)
    (high : 2 ^ 63 ≤ a + b) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toInt < (BitVec.ofNat 64 a).toInt := by
  rw [toInt_small low, ← BitVec.ofNat_add, BitVec.toInt_ofNat', Int.bmod]
  omega

set_option maxRecDepth 65536 in
/-- The loop goes on with the transaction `j`. Those before have the fees `fees`. -/
theorem leads_joinInputs (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep + 872 ≤ depth) {rest : Nat} (enough : 4 * G.fee ≤ rest)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (view : Shown G.p.readable 8 (u 13, 8))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (chain : ChainAt G S (u 11) (h :: l))
    (field : Shown G.p.readable 8 (u 10 + 48#64, 8)) (field' : Within S.I (u 10 + 48#64, 8))
    (old : MaturityAt G S (S.data (u 10 + 48#64)))
    (rows : Pointers G S (BoxAt G S) d txs) (list : JoinTxs txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (d + BitVec.ofNat 64 (8 * i)))) (r : Nat) :
    ∀ (j fees k n : Nat) (q : Nat → Word) (heap : Memory) (new hs : List (Word × Nat))
      (t : CoinTable), j + r = txs.length → fees < 2 ^ 63 →
    joinInputsCost G V (txs.drop j) n + rest ≤ k →
    JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t n m₁
      heap →
    JoinKept u p heap → JoinSetup u d txs.length p2sh segwit heap →
    JoinInputRegs G u d txs.length j fees q →
    (∀ q last, JoinError G start ks m₁ q last →
      (¬∃ t' fees', CoinTable.Joins l.length t (txs.drop j) fees t' fees') → claim q last) →
    (∀ q last new hs k n t' fees', CoinTable.Joins l.length t (txs.drop j) fees t' fees' →
      fees' < 2 ^ 63 → rest ≤ k →
      JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t' n m₁
        last → JoinKept u p last → JoinSetup u d txs.length p2sh segwit last →
      q 2 = u 2 + 18446744073709551368#64 → q 27 = G.thread → q 7 = d →
      q 8 = BitVec.ofNat 64 fees' → q 11 = BitVec.ofNat 64 txs.length →
      Leads G.p G.lib ⟨0x2fc452#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) →
    Leads G.p G.lib ⟨0x2fc3be#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨node_, up, skip, work⟩ := id chain
  have own_ := node_.own
  have shown_ := node_.shown
  have height := node_.height
  have low := node_.low
  induction r with
  | zero =>
    intro j fees k n q heap new hs t eq fits cheap state kept setup regs _ done
    obtain rfl : j = txs.length := by omega
    have state' := state
    obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
      pool, others, far, coins, same, fresh⟩ := state
    obtain ⟨top, thread, at6, at7, at8, at9, at11⟩ := regs
    have still := now.world.still
    rw [List.drop_length] at done cheap
    go_run
    rw [ite_eq_left le_rfl]
    exact done q heap new hs k n t fees ⟨rfl, rfl⟩ fits (by simpa [joinInputsCost] using cheap)
      state' kept setup top thread at7 at8 at11
  | succ r ih =>
    intro j fees k n q heap new hs t eq fits cheap state kept setup regs bad done
    have lt : j < txs.length := by omega
    obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
      pool, others, far, coins, same, fresh⟩ := state
    obtain ⟨back, chain_, node, block, view_, none, best, hash, map⟩ := kept
    obtain ⟨data, size, hashes, witness, state_⟩ := setup
    obtain ⟨top, thread, at6, at7, at8, at9, at11⟩ := regs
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
    have sums := list.sums _ mem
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
    rw [signed_height (by omega)]
    refine leads_renew now pool others far (leads_checkInputs (hs := hs) (n := n) (t := t) (p := p)
      (bs := bs) (txs := txs) (i := j) (tx := tx) (height := l.length) lib gl
      ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ ?ready pool.able
      ?_ ?_ ?_ ?_ ?coins ?_ two small.1 small.2.1 pos sums ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?after
    case coins => exact coins.same lib.maps (pool.same
      (w := [(u 2 + 18446744073709551368#64, 248)]) (by region) (by region))
    case after =>
      go_next v last ⟨renew, others, same', verdict, fee_, hs', coins, fresh'⟩
      obtain ⟨pool, far, fresh'⟩ := renew hs' fresh'
      replace same := same_all same same'
      have fresh₂ : ∀ s ∈ hs', Fresh G start last hs₀ s := fun s mem => (fresh' s mem).trace fresh
      by_cases pays : t.Pays l.length tx
      · obtain ⟨at10, -⟩ := fee_ pays
        replace verdict := verdict.1 pays
        have less := pays.fee_low
        change v 10 = BitVec.ofNat 64 (t.feeOf l.length tx) at at10
        have money : Consensus.maxMoney = 2100000000000000 := by decide
        rw [money] at less
        have kept' : JoinKept u p last := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have setup' : JoinSetup u d txs.length p2sh segwit last := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory, state_]
        go_run
        by_cases fits' : fees + t.feeOf l.length tx < 2 ^ 63
        · rw [ite_eq_right (by
            rw [← BitVec.ofNat_add, toInt_small (by omega), toInt_small (by omega)]; omega)]
          go_run
          refine leads_callConnect (i := j) (tx := tx) (height := l.length) (n := n) (t := t)
            (c := []) (p := p) (h := 0#64) (v := u 13) (e := 0) (zs := []) (hs := hs') lib gl
            now (by simpa using pool) others ?off ?far ?code ?coins ?spent one two small.1 small.2.1
            small.2.2.1 small.2.2.2 (by omega) ?stores ?link ?top ?thread ?at10 ?at11 ?at_ ?at13
            (by omega) ?sub ?use ?inner ?own ?cheap ?args view ?map ?clear ?next
          case off => simpa using far
          case far => exact fun _ _ => away_nil
          case code => exact ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
          case coins => exact coins.same lib.maps (pool.same
            (w := [(u 2 + 18446744073709551368#64, 248)]) (by region) (by region))
          case at_ =>
            simp only [↓readPut]
            exact signed_height (by omega)
          case map => simp only [readMemory]
          case spent => exact .inl ⟨rfl, rfl⟩
          case next =>
            go_next v heap' ⟨others, bytes, hs', t', c', coins, -, pool, far, fresh', -, result⟩
            rw [List.append_nil] at pool far fresh'
            replace fresh₂ := fun s mem => (fresh' s mem).trace (by simpa using fresh₂)
            replace same := same_all same bytes
            have kept' : JoinKept u p heap' := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
            have setup' : JoinSetup u d txs.length p2sh segwit heap' := by
              refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory, state_]
            obtain ⟨x, step⟩ := Option.isSome_iff_exists.mp (CoinTable.connect_some pays)
            rw [step] at result
            obtain ⟨at10, at11, rfl, -⟩ := result
            go_run 0x2ee
            refine ih (j + 1) (fees + t.feeOf l.length tx) _ _ _ heap' new hs' x.1 (by omega)
              fits' (by omega) ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
                connect⟩, header⟩, now, pool, others, far, coins, same, fresh₂⟩ kept' setup'
              ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (fun q last error no => bad q last error fun
                ⟨t', fees', _, _, y, at_, joins⟩ => no ⟨t', fees', ?_⟩)
              fun q last new hs k n t' fees' joins => done q last new hs k n t' fees'
                ⟨pays, fits', x, step, joins⟩
            case refine_8 =>
              cases step.symm.trans at_
              exact joins
            all_goals simp only [↓readPut, BitVec.ofNat_add, next]
          all_goals (try go_side)
        · rw [ite_eq_left (sum_wraps fits less (by omega))]
          refine joinError_fees lib gl (by omega) (by omega) frame away' link thread'
            ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
              pool, others, far, coins, same, fresh₂⟩ kept' ?_ ?_ fun q last error =>
              bad q last error fun ⟨_, _, _, fits, _⟩ => fits' fits
          all_goals simp only [↓readPut]
      · replace verdict := verdict.2 pays
        go_run
        go_return
        exact bad _ _ ⟨by simp only [↓readPut], same, others.fresh start⟩
          fun ⟨_, _, pays', _⟩ => pays pays'
    case ready =>
      refine now.ready_pool pool ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
    case refine_1 => exact (pool.less (qs := [(u 13, 8)]) (by region)).away
    case refine_4 => simp only [↓readPut, readMemory]
    all_goals (try go_side)

end BtcLean.Impl.ISA.RV64.Chain
