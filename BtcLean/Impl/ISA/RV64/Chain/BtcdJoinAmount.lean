import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinErrors
import BtcLean.Impl.ISA.RV64.Chain.Go.ConnectParams

/-!
  # The amount of the coinbase transaction in btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinOuts`: the loop adds the amounts of the outputs.
  * `leads_joinAmount`: the function goes on if the coinbase transaction gets at most the subsidy
    and the fees. Otherwise it returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u r : Nat → Word} {start m m₁ : Memory}
  {ws hs₀ hs ks new : List (Word × Nat)} {cost depth n k fees : Nat} {p d : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {h : BlockHeader} {l : List BlockHeader} {P : ChainParams}
  {claim : (Nat → Word) → Memory → Prop} {q : Nat → Word} {heap : Memory}

set_option maxRecDepth 65536 in
/-- The first `i` outputs have the sum `s`. -/
theorem leads_joinOuts {post : State → Prop} (connect : Linked G.p BtcdConnectRV64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List TxOut) {i s : Nat}
    (count : i + xs.length = n) (len : r 6 = BitVec.ofNat 64 n) (index : r 10 = BitVec.ofNat 64 i)
    (total : r 9 = BitVec.ofNat 64 s) (rows : Pointers G S (OutputAt G S) (r 7) xs)
    (next : ∀ q, q 9 = BitVec.ofNat 64 (s + (xs.map fun o => o.value.toNat).sum) →
      Keeps [1, 2, 8, 27] q r → Leads G.p G.lib ⟨0x2f68ea#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2f68e6#64, r, m⟩ post := by
  induction xs generalizing r i s with
  | nil =>
    obtain rfl : i = n := by simpa using count
    go_run
    rw [ite_eq_right (by omega)]
    exact next _ (by simpa using total) (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have value := one.value
    have shown' := one.shown
    have own' := one.own
    rw [List.length_cons] at count
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc] at next
    go_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run 0x3ae
    exact ih (i := i + 1) (s := s + x.value.toNat) (by omega) (by go_word) (by go_word)
      (by go_word) (by simpa only [↓readPut, readKnown] using rest)
      fun q sum kept => next q sum (by rv_keeps)

/-- The word of the subsidy after less than 2^31 halvings. -/
theorem subsidy_word {a b : Nat} (low : a < 2 ^ 31) (small : b < 2 ^ 31) (pos : 0 < b) :
    (5000000000#64 >>> ((quotient true ((BitVec.ofNat 64 a).setWidth 32)
        ((BitVec.ofNat 64 b).setWidth 32)).signExtend 64 &&& 63#64).toNat &&&
      0#64 - if ((quotient true ((BitVec.ofNat 64 a).setWidth 32)
        ((BitVec.ofNat 64 b).setWidth 32)).signExtend 64).toNat < 64 then 1#64 else 0#64) =
      BitVec.ofNat 64 (blockSubsidy b a) := by
  have less : a / b < 2 ^ 31 := lt_of_le_of_lt (Nat.div_le_self _ _) low
  rw [narrow_ofNat, narrow_ofNat, quotient_small low small pos, signed_small less,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), blockSubsidy]
  generalize a / b = n at less ⊢
  by_cases lt : n < 64
  · rw [ite_eq_left lt, ite_eq_right (by omega)]
    clear less
    revert n
    decide
  · rw [ite_eq_right lt, ite_eq_left (by omega)]
    exact BitVec.and_zero

set_option maxRecDepth 65536 in
/-- The function compares the outputs of the coinbase transaction with the subsidy and the fees. -/
theorem leads_joinLimit {out sub : Nat} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 4 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (state : JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t
      n m₁ heap) (kept : JoinKept u p heap) (fits : fees < 2 ^ 63) (less : sub ≤ 5000000000)
    (little : out ≤ 2100000000000000)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread)
    (at7 : q 7 = BitVec.ofNat 64 sub + BitVec.ofNat 64 fees) (at9 : q 9 = BitVec.ofNat 64 out)
    (bad : ∀ q last, JoinError G start ks m₁ q last →
      ¬(fees + sub < 2 ^ 63 ∧ out ≤ fees + sub) → claim q last)
    (done : fees + sub < 2 ^ 63 → out ≤ fees + sub → Leads G.p G.lib ⟨0x2f6930#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2f692c#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  have code := state.code.connect
  go_run
  rw [add_comm, ← BitVec.ofNat_add, toInt_small (a := out) (by omega)]
  by_cases fits' : fees + sub < 2 ^ 63
  · rw [toInt_small (by omega)]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact joinError_amount lib gl deep cheap frame away link thread' state kept top thread
        fun q last error => bad q last error (by omega)
    · exact done fits' (by omega)
  · rw [ite_eq_left (by rw [BitVec.toInt_ofNat', Int.bmod]; omega)]
    exact joinError_amount lib gl deep cheap frame away link thread' state kept top thread
      fun q last error => bad q last error (by omega)

set_option maxRecDepth 65536 in
/-- The first transaction is the coinbase transaction. -/
theorem leads_joinAmount (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 4 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (chain : ChainAt G S (u 11) (h :: l))
    (field : Shown G.p.readable 8 (u 10 + 48#64, 8)) (field' : Within S.I (u 10 + 48#64, 8))
    (rules : RulesAt G S (S.data (u 10 + 48#64)) P)
    (rows : Pointers G S (BoxAt G S) d txs) (list : JoinTxs txs) (some : txs ≠ [])
    (state : JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t
      n m₁ heap) (kept : JoinKept u p heap) (fits : fees < 2 ^ 63)
    (top : q 2 = u 2 + 18446744073709551368#64) (thread : q 27 = G.thread) (at7 : q 7 = d)
    (at8 : q 8 = BitVec.ofNat 64 fees) (at11 : q 11 = BitVec.ofNat 64 txs.length)
    (bad : ∀ q last, JoinError G start ks m₁ q last →
      ¬(fees + blockSubsidy P.subsidyHalvingInterval l.length < 2 ^ 63 ∧
        (txs.head?.map Tx.valueOut).getD 0 ≤
          fees + blockSubsidy P.subsidyHalvingInterval l.length) → claim q last)
    (done : ∀ q, fees + blockSubsidy P.subsidyHalvingInterval l.length < 2 ^ 63 →
      (txs.head?.map Tx.valueOut).getD 0 ≤ fees + blockSubsidy P.subsidyHalvingInterval l.length →
      q 2 = u 2 + 18446744073709551368#64 → q 27 = G.thread → q 10 = u 10 →
      q 6 = S.data (u 10 + 48#64) → q 14 = u 11 → q 15 = BitVec.ofNat 64 l.length →
      Leads G.p G.lib ⟨0x2f6930#64, q, heap⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2f68ba#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  have state' := state
  have kept' := kept
  have away' := away
  obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
    pool, others, far, coins, same, fresh⟩ := state
  obtain ⟨back, chain_, node, block, view_, none, best, hash, map⟩ := kept
  obtain ⟨node_, up, skip, work⟩ := id chain
  have own_ := node_.own
  have shown_ := node_.shown
  have height := node_.height
  have low := node_.low
  have money : Consensus.maxMoney = 2100000000000000 := by decide
  obtain _ | ⟨tx, rest⟩ := txs
  · exact absurd rfl some
  obtain ⟨shown, own, box, -⟩ := rows
  have msg := box.msg
  have txShown := msg.shown
  have txOwn := msg.own
  have boxShown := box.shown
  have boxOwn := box.own
  have len := msg.outs.len
  have few := msg.outs.room
  have sums := list.sums tx (.head _)
  rw [money] at sums
  have less := list.length
  have still := now.world.still
  obtain ⟨cap, space, fit, small⟩ := few
  go_run
  rw [ite_eq_right (count_ne_zero (by omega) (by simp))]
  go_run 0x3ae
  refine leads_joinOuts connect still (by omega) tx.body.outputs.val (i := 0) (s := 0)
    (n := tx.body.outputs.val.length) (by omega) (by simp only [↓readPut]) (by simp only [↓readPut])
    (by simp only [↓readPut]) (by simpa only [↓readPut] using msg.outputs) fun v sum kept => ?_
  have interval := rules.interval
  have shown₁ := rules.shown
  have own₁ := rules.own
  have small₁ := rules.small
  have top' : v 2 = u 2 + 18446744073709551368#64 :=
    (kept 2 (by simp)).trans (by simp only [↓readPut])
  have thread'' : v 27 = G.thread := (kept 27 (by simp)).trans (by simp only [↓readPut])
  have at8' : v 8 = BitVec.ofNat 64 fees := (kept 8 (by simp)).trans (by simp only [↓readPut])
  clear kept
  go_run
  rw [signed_height small₁]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · go_run 0x3f4
    have zero : P.subsidyHalvingInterval = 0 := by
      have := congrArg BitVec.toNat yes
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have value : blockSubsidy P.subsidyHalvingInterval l.length = 5000000000 := by
      rw [zero, blockSubsidy, Nat.div_zero]
      rfl
    rw [value] at bad done
    refine leads_joinLimit (out := tx.valueOut) lib gl deep cheap frame away' link thread' state'
      kept' fits le_rfl sums ?_ ?_ ?_ ?_ bad fun one two => done _ one two ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [↓readPut]
    · rw [Nat.zero_add, Tx.valueOut]
    · exact signed_height (by omega)
  · go_run 0x3f4
    have pos : 0 < P.subsidyHalvingInterval := Nat.pos_of_ne_zero fun zero => no (by rw [zero])
    rw [subsidy_word (by omega) small₁ pos]
    have low' := blockSubsidy_le_initial P.subsidyHalvingInterval l.length
    refine leads_joinLimit (out := tx.valueOut) lib gl deep cheap frame away' link thread' state'
      kept' fits low' sums ?_ ?_ ?_ ?_ bad fun one two => done _ one two ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [↓readPut]
    · rw [Nat.zero_add, Tx.valueOut]
    · exact signed_height (by omega)

end BtcLean.Impl.ISA.RV64.Chain
