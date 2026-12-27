import BtcLean.Impl.ISA.RV64.Chain.BtcdCostEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdCountTx
import BtcLean.Impl.ISA.RV64.Chain.BtcdHashAll

/-!
  # The witnesses in btcd's GetSigOpCost on RV64

  Checked claims:
  * `leads_costRest`: the function adds the witness counts to the cost of the scripts.
  * `scriptCost_add`: the sum is the cost of the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start heap : Memory}
  {ws hs hs₀ new : List (Word × Nat)} {cost depth k n i : Nat} {p sum : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {flags : Flags} {q : Nat → Word}

/-- The function takes at most this much from the heap. -/
def sigCost (G : Program) (tx : Tx) : Nat :=
  countCost G tx + (scriptHashCost G tx + scriptHashCost G tx)

/-- The scripts of the coins and the witness items of a transaction are short. -/
structure ShortSpends (t : CoinTable) (tx : Tx) : Prop where
  /-- The scripts of the coins. -/
  coins : ∀ x ∈ slots tx, ShortCoin t x.input.prevout
  /-- The witness items. -/
  items : ∀ x ∈ slots tx, ShortWitness x

/-- The result of `GetSigOpCost`. If the view lacks a coin, then the function may return no error,
and the cost can be wrong. -/
def CostResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (tx : Tx)
    (total : Word) (q : Nat → Word) (last : Memory) : Prop :=
  (q 11 = 0#64 ∨ q 11 = ruleErrorTable) ∧
    (tx.Coinbase ∨ t.HasCoins (slots tx) → q 11 = 0#64 ∧ q 10 = total) ∧
    ∃ hs', BlockCoins G S V last p bs txs hs' t n ∧ ∀ s ∈ hs', Fresh G m last hs s

set_option maxRecDepth 65536 in
/-- The scripts have the cost `sum`. -/
theorem leads_costRest (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (box : BoxAt G S (u 10) tx) (one : bs[i]? = some (u 10)) (two : txs[i]? = some tx)
    (small : tx.strippedSize < 2 ^ 31) (many : tx.body.inputs.val.length < 2 ^ 31)
    (short : ShortSpends t tx) (deep : G.deep + 408 ≤ depth) (cheap : scriptHashCost G tx ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551376#64, 240))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32))
    (away : Separate (costWrites (u 2) 32) [(u 12, 8)]) (view : Shown G.p.readable 8 (u 12, 8))
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (state : CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 32 depth new k p bs txs hs t n
      heap) (kept : CostKept u p heap) (top : q 2 = u 2 + 18446744073709551376#64)
    (thread : q 27 = G.thread) (total : q 5 = sum)
    (first : readLE heap (u 2 + 16#64) 1 = if tx.Coinbase then 1#64 else 0#64)
    (segwit : readLE heap (u 2 + 33#64) 1 = if flags.witness then 1#64 else 0#64)
    (old : ∀ s ∈ hs, Fresh G start heap hs₀ s) :
    Leads G.p G.lib ⟨0x2f799e#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectSigCostBase, u, start⟩ ws cost
        (CostResult G S V start p bs txs hs₀ t n tx (sum + BitVec.ofNat 64
          (if tx.Coinbase then 0 else if flags.witness then
            t.witnessSum flags (slots tx) else 0)))) := by
  have done : ∀ (q : Nat → Word) (last : Memory) (new : List (Word × Nat)) (k : Nat) (total : Word),
      CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 32 depth new k p bs txs hs t n last →
      CostKept u p last → q 2 = u 2 + 18446744073709551376#64 → q 27 = G.thread → q 5 = total →
      Leads G.p G.lib ⟨0x2f79d4#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectSigCostBase, u, start⟩ ws cost
          (CostResult G S V start p bs txs hs₀ t n tx total)) := by
    intro q last new k total state kept top thread at5
    obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
      coins⟩ := state
    obtain ⟨back, tx_, saved, map⟩ := kept
    delta costWrites costHolds at *
    go_run
    go_return
    exact ⟨.inl rfl, fun _ => ⟨rfl, rfl⟩, hs, coins,
      fun s one => (old s one).last (pool.held s one)⟩
  have msg := box.msg
  have head := box.shown
  have head' := box.own
  have body := msg.shown
  have body' := msg.own
  have ins := msg.inputs
  have count := msg.ins.len
  simp only [BitVec.add_assoc, addLiterals] at count
  have length := slots_length tx
  have state' := state
  have kept' := kept
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨back, tx_, saved, map⟩ := kept
  have away' := away
  delta costWrites costHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have still := now.world.still
  have skirts := now.skirts
  go_run
  cases on : flags.witness with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
    refine done _ heap new k _ state' kept' (by tx_fact) (by tx_fact) ?_
    simp only [↓readPut, Bool.false_eq_true, ite_false, ite_self]
    exact (BitVec.add_zero _).symm
  | true =>
    rw [ite_eq_left rfl, ite_eq_right (by decide)]
    go_run
    by_cases yes : tx.Coinbase
    · rw [ite_eq_left yes, ite_eq_right (by decide)]
      refine done _ heap new k _ state' kept' (by tx_fact) (by tx_fact) ?_
      simp only [↓readPut]
      rw [ite_eq_left yes]
      exact (BitVec.add_zero _).symm
    · rw [ite_eq_right yes, ite_eq_left rfl]
      go_run 0xfa
      refine leads_name (fun mid => CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 32 depth
          new k p bs txs hs t n mid ∧ CostKept u p mid ∧
          readLE mid (u 2 + 18446744073709551512#64) 8 = BitVec.ofNat 64 (slots tx).length)
        ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now.stores ?_,
          pool.stores now.able ?_, coins.same lib.maps ?same⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ ?rest
      case same =>
        exact pool.same (w := [(u 2 + 18446744073709551376#64, 240)]) (by region) (by region)
      case rest =>
        clear now pool coins jumps reads sigs scripts merkle sizes sanity code connect map back tx_
          saved still skirts
        intro mid ⟨state, kept, count⟩
        have both : tx.Coinbase ∨ t.HasCoins (slots tx) ↔ t.HasCoins (slots tx) := or_iff_right yes
        refine leads_costEach (xs := slots tx) (d := S.data (S.data (u 10) + 8#64)) (i := i)
          (tx := tx) (flags := flags) lib gl on one two small deep frame args away' view link
          thread' ins (by rw [length]; exact many) ?_ short.coins short.items (slots tx).length 0 k
          sum _ mid new (Nat.zero_add _) (by rw [length]; exact cheap) state kept count
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (fun q last out no => ?_) fun q last new k all state kept
            regs => ?_
        case refine_8 =>
          rw [List.drop_zero, ← both] at no
          obtain ⟨table, hs', coins, fresh⟩ := out
          exact ⟨.inr table, fun yes => absurd yes no, hs', coins, fun s mem => (fresh s mem).trace
            old⟩
        case refine_9 =>
          refine done q last new k _ state kept regs.top regs.thread ?_
          rw [regs.total, List.drop_zero, ite_eq_right yes, ite_eq_left rfl]
        · intro x mem
          have := (script_size_le tx).1 x.input (by
            rw [← slots_inputs]; exact List.mem_map_of_mem mem)
          omega
        all_goals simp only [↓readPut, BitVec.add_zero, Nat.mul_zero]
      all_goals first | simp only [readMemory] | region

/-- The part of the cost for the scripts. -/
def scriptCost (t : CoinTable) (flags : Flags) (tx : Tx) : Nat :=
  (tx.legacySigOpCount + if flags.p2sh then if tx.Coinbase then 0 else t.hashSum (slots tx) else 0)
    * 4

/-- The two parts are the whole cost. -/
theorem scriptCost_add : scriptCost t flags tx + (if tx.Coinbase then 0 else
    if flags.witness then t.witnessSum flags (slots tx) else 0) = t.sigOpCost flags tx := by
  unfold scriptCost CoinTable.sigOpCost
  have off (no : ¬flags.witness = true) (xs : List SegwitInput) : t.witnessSum flags xs = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold CoinTable.witnessSum CoinTable.coinSum at ih ⊢
      rw [List.map_cons, List.sum_cons, ih]
      cases coinOf (t.entry x.input.prevout) with
      | none => rfl
      | some c => simp [countWitnessSigOps, no]
  by_cases first : tx.Coinbase
  · simp [first]
  · by_cases segwit : flags.witness = true
    · by_cases hash : flags.p2sh = true <;>
        simp only [first, hash, segwit, Bool.false_eq_true, ite_true, ite_false] <;> omega
    · by_cases hash : flags.p2sh = true <;>
        simp only [first, hash, segwit, off segwit, Bool.false_eq_true, ite_true, ite_false] <;>
          omega

/-- The code multiplies by four with a shift. -/
theorem shift_four (n : Nat) : BitVec.ofNat 64 n <<< 2 = BitVec.ofNat 64 (n * 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq, Nat.mod_mul_mod]

end BtcLean.Impl.ISA.RV64.Chain
