import BtcLean.Impl.ISA.RV64.Chain.BtcdBoxHash
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectCall

/-!
  # The transactions of a block in btcd's connectTransactions on RV64

  Checked claims:
  * `leads_connectEach`: the loop connects the transactions one after the other.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {r u : Nat → Word}
  {m start heap : Memory} {n height : Nat} {p d x v b h : Word}
  {hs hs₀ zs ks ws new : List (Word × Nat)} {depth k cost e : Nat} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {c : List Coin} {hash : Hash256}

/-- What `connectTransactions` writes besides the coins. -/
abbrev connectAllWrites (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551552#64, 64), (x + 8#64, 24), (v + 8#64, 32)]

/-- What it relies on. The block is at `b`. -/
abbrev connectAllHolds (x v b : Word) : List (Word × Nat) :=
  [(x + 18446744073709551552#64, 64), (x + 8#64, 24), (v + 8#64, 32), (v, 8), (b + 64#64, 4)]

/-- The number of outputs of these transactions. -/
def outCount (txs : List Tx) : Nat := (txs.map fun tx => tx.body.outputs.val.length).sum

/-- The transactions take at most this much from the heap. The view has at most `n` keys. -/
def connectAllCost (G : Program) (V : CoinMapView) : List Tx → Nat → Nat
  | [], _ => 0
  | tx :: txs, n => connectCost G V tx n + connectAllCost G V txs (n + tx.body.outputs.val.length)

/-- The sizes of these transactions fit into the registers. -/
def Bounded (tx : Tx) : Prop :=
  tx.strippedSize < 2 ^ 31 ∧ tx.body.inputs.val.length < 2 ^ 31 ∧
    tx.body.outputs.val.length < 2 ^ 31 ∧
      ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31

/-- The state of `connectTransactions` between two transactions. The ranges `ks` have the hash of
the block. -/
structure ConnectState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v b : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs₀ hs zs ks : List (Word × Nat)) (h : Word) (n : Nat) (t : CoinTable) (c : List Coin)
    (e : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551552#64) depth (connectAllWrites x v)
    (connectAllHolds x v b) new k heap
  /-- The function owns the coins, the ids and the slice. -/
  pool : Pool G S A (x + 18446744073709551552#64) (connectAllHolds x v b) (hs ++ zs) heap
  /-- It owns the hash. -/
  other : Pool G S A (x + 18446744073709551552#64) (connectAllHolds x v b) ks heap
  /-- These ranges are separate. -/
  off : ∀ s ∈ hs ++ zs, Away s ks
  /-- The coins are not in the slice. -/
  far : ∀ s ∈ hs, Away s zs
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n
  /-- The slice. -/
  spent : SpentAt G S heap h zs c e
  /-- All ranges are new or belong to the caller. -/
  fresh : ∀ s ∈ hs ++ zs, Fresh G A.mem heap (hs₀ ++ zs) s
  /-- The hash has not changed. -/
  same : ∀ s ∈ ks, Same s A.mem heap

/-- What the function keeps on its stack. -/
structure ConnectKept (u : Nat → Word) (height len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551552#64) 8 = u 1
  /-- The number of transactions. -/
  count : readLE m (u 2 + 18446744073709551600#64) 8 = BitVec.ofNat 64 len
  /-- The view. -/
  view : readLE m (u 2 + 8#64) 8 = u 10
  /-- The block. -/
  block : readLE m (u 2 + 16#64) 8 = u 11
  /-- The pointer to the slice of spent coins. -/
  list : readLE m (u 2 + 24#64) 8 = u 12
  /-- The height of the block. -/
  at_ : readLE m (u 11 + 64#64) 4 = BitVec.ofNat 64 height
  /-- The map of the view. -/
  map : readLE m (u 10) 8 = p

set_option maxRecDepth 65536 in
/-- The loop connects the transactions from the number `i` on. The pointers to them start at
`d`. -/
theorem leads_connectEach {claim : (Nat → Word) → Memory → Prop}
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (rows : Pointers G S (BoxAt G S) d txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (d + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31)
    (link : (u 1).toNat % 2 = 0) (thread : u 27 = G.thread) (deep : G.deep + 768 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551552#64, 64))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (view : Shown G.p.readable 8 (u 10, 8)) (block : Shown G.p.readable 8 (u 11, 104))
    (away : Separate (connectAllWrites (u 2) (u 10)) [(u 10, 8), (u 11 + 64#64, 4)]) (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory) (hs new : List (Word × Nat)) (t : CoinTable)
      (c : List Coin) (n : Nat),
      i + j = txs.length →
    ConnectState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 10) (u 11) depth new
      (k + connectAllCost G V (txs.drop i) n) p bs txs hs₀ hs zs ks (u 12) n t c
      (((txs.drop i).flatMap spentBy).length + e) heap →
    ConnectKept u height txs.length p heap →
    q 2 = u 2 + 18446744073709551552#64 → q 27 = u 27 → q 5 = BitVec.ofNat 64 i →
    q 10 = d + BitVec.ofNat 64 (8 * i) → q 11 = BitVec.ofNat 64 txs.length →
    (∀ q heap hs new t' c' n', n' = n + outCount (txs.drop i) →
      t.connectTxs? height (txs.drop i) = some (t', c') →
      ConnectState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 10) (u 11) depth new k p bs txs hs₀ hs zs
        ks (u 12) n' t' (c ++ c') e heap →
      ConnectKept u height txs.length p heap →
      q 2 = u 2 + 18446744073709551552#64 → q 27 = u 27 →
      Leads G.p G.lib ⟨0x2f275a#64, q, heap⟩
        (Returned G ⟨btcdRV64CoinConnectAllBase, u, start⟩ ws cost claim)) →
    (∀ q last hs new t' c' n', n' ≤ n + outCount (txs.drop i) →
      t.connectTxs? height (txs.drop i) = none → q 10 ≠ 0#64 →
      ConnectState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 10) (u 11) depth new k p bs txs hs₀ hs zs
        ks (u 12) n' t' c' e last → claim q last) →
    Leads G.p G.lib ⟨0x2f2736#64, q, heap⟩
      (Returned G ⟨btcdRV64CoinConnectAllBase, u, start⟩ ws cost claim) := by
  induction j with
  | zero =>
    intro i q heap hs new t c n eq state kept top thread' at5 at10 at11 done _
    obtain rfl : i = txs.length := by omega
    have code := state.code.coins
    go_run
    rw [ite_eq_left le_rfl]
    refine done _ _ hs new t [] n ?_ ?_ ?_ kept top thread'
    · simp [outCount]
    · simp [CoinTable.connectTxs?]
    · simpa [connectAllCost] using state
  | succ j ih =>
    intro i q heap hs new t c n eq state kept top thread' at5 at10 at11 done lost
    have lt : i < txs.length := by omega
    have state' := state
    obtain ⟨code, now, pool, other, off, far, coins, spent, fresh, same⟩ := state
    obtain ⟨shown, own', box⟩ := rows.at_ lt
    obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
    obtain ⟨back, count, saved, saved', list, at_, map⟩ := kept
    delta connectAllWrites connectAllHolds at *
    obtain ⟨clear, clear', clear'', -⟩ := away
    simp only [List.cons_append, List.nil_append] at clear clear' clear''
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    have here := at_bs i lt
    generalize at_a : d + BitVec.ofNat 64 (8 * i) = a at *
    have still := now.world.still
    have skirts := now.skirts
    go_run
    have bound := small _ (List.getElem_mem lt)
    rw [List.drop_eq_getElem_cons lt] at done lost
    refine leads_callConnect (i := i) (tx := txs[i]) (height := height) (n := n) (t := t) (c := c)
      (p := p) (h := u 12) (v := u 10) (e := ((txs.drop (i + 1)).flatMap spentBy).length + e) lib gl
      now pool other off far ?code ?coins ?spent here (List.getElem?_eq_getElem lt) bound.1
      bound.2.1 bound.2.2.1 bound.2.2.2
      low ?stores ?link ?top ?thread ?at10 ?at11 ?at_ ?at13 deep ?sub ?use ?inner ?own ?cheap ?args
      view ?map ?clear ?next
    case code => exact ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
    case coins =>
      refine coins.same lib.maps fun s mem => pool.same
        (w := [(u 2 + 18446744073709551552#64, 64)]) ?_ ?_ s (List.mem_append_left _ mem) <;>
          go_side
    case spent =>
      rw [List.drop_eq_getElem_cons lt, List.flatMap_cons, List.length_append, Nat.add_assoc]
        at spent
      refine spent.same fun s mem => pool.same
        (w := [(u 2 + 18446744073709551552#64, 64)]) ?_ ?_ s (List.mem_append_right _ mem) <;>
          go_side
    case at_ =>
      simp only [↓readPut]
      exact signed_height low
    case cheap =>
      rw [List.drop_eq_getElem_cons lt, connectAllCost]
      omega
    case map => simp only [readMemory]
    case next =>
      go_next v heap' ⟨other, bytes, hs', t', c', coins, spent, pool, off, fresh', far, result⟩
      have kept : ConnectKept u height txs.length p heap' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      have slot : readLE heap' (u 2 + 18446744073709551592#64) 8 = BitVec.ofNat 64 i := by
        simp only [readMemory]
      have place : readLE heap' (u 2 + 18446744073709551608#64) 8 = a := by
        simp only [readMemory]
      have number := kept.count
      replace fresh := fun s mem => Fresh.trace (fresh' s mem) fresh
      replace same : ∀ s ∈ ks, Same s start heap' := fun s mem => same_trans (same s mem)
        (bytes s mem)
      have code : CoinCode G.p heap' :=
        ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
      have code' := code.coins
      go_run
      cases step : t.connectTx? height txs[i] with
      | none =>
        rw [step] at result
        rw [ite_eq_right result]
        go_run
        go_return
        refine lost _ _ hs' new t' c' _ ?_ ?_ ?_
          ⟨code, now.cheaper ?_, pool, other, off, far, coins,
          spent.fewer (Nat.le_add_left _ _), fresh, same⟩
        · rw [outCount, List.map_cons, List.sum_cons, ← Nat.add_assoc]
          exact Nat.le_add_right _ _
        · rw [CoinTable.connectTxs?, step, Option.bind_none]
        · simpa only [↓readPut] using result
        · rw [List.drop_eq_getElem_cons lt, connectAllCost]
          omega
      | some x =>
        obtain ⟨t₁, c₁⟩ := x
        rw [step] at result
        obtain ⟨zero, zero', rfl, rfl⟩ := result
        rw [ite_eq_left zero]
        go_run 0x46
        refine ih (i + 1) _ heap' hs' new t' _ _ (by omega) ⟨code, now.cheaper ?_, pool, other, off,
          far, coins, spent, fresh, same⟩ kept ?_ ?_ ?_ ?_ ?_
            (fun q last hs new t₂ c₂ N eq after state =>
              done q last hs new t₂ (c₁ ++ c₂) N ?_ ?_ ?_)
            fun q last hs new t₂ c₂ N le after => lost q last hs new t₂ c₂ N ?_ ?_
        · rw [List.drop_eq_getElem_cons lt, connectAllCost]
          omega
        · simp only [↓readPut]
        · simp only [↓readPut]
          exact thread.symm
        · simp only [↓readPut]
          exact (BitVec.ofNat_add i 1).symm
        · simp only [↓readPut]
          rw [← at_a, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
        · simp only [↓readPut]
        · rw [eq, outCount, outCount, List.map_cons, List.sum_cons, ← Nat.add_assoc]
        · rw [CoinTable.connectTxs?, step, Option.bind_some, after]
          rfl
        · rwa [← List.append_assoc]
        · rw [outCount, List.map_cons, List.sum_cons, ← Nat.add_assoc]
          exact le
        · rw [CoinTable.connectTxs?, step, Option.bind_some, after]
          rfl
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
