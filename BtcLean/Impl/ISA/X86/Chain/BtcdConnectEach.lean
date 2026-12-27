import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEach
import BtcLean.Impl.ISA.X86.Chain.BtcdBoxHash
import BtcLean.Impl.ISA.X86.Chain.BtcdConnectCall
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # The transactions of a block in btcd's connectTransactions on x86-64

  Checked claims:
  * `leads_connectEach`: the loop connects the transactions one after the other.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins BoxAt CoinMapView Fresh Given Now Pointers
  Pool SpentAt same_trans)
open BtcLean.Impl.ISA.RV64.Chain (Bounded outCount)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word}
  {start : Memory} {height : Nat} {p d : Word}
  {hs₀ zs ks ws : List (Word × Nat)} {depth k cost e D : Nat} {bs : List Word}
  {txs : List Tx} {g₀ : Flags} {fs : Word}

/-- What `connectTransactions` writes besides the coins. -/
abbrev connectAllWrites (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551544#64, 72), (x + 8#64, 24), (v + 8#64, 32)]

/-- What it relies on. The block is at `b`. -/
abbrev connectAllHolds (x v b : Word) : List (Word × Nat) :=
  [(x + 18446744073709551544#64, 72), (x + 8#64, 24), (v + 8#64, 32), (x, 8), (v, 8),
    (b + 64#64, 4)]

/-- The transactions take at most this much from the heap. The view has at most `n` keys. -/
def connectAllCost (G : Program) (V : CoinMapView) : List Tx → Nat → Nat
  | [], _ => 0
  | tx :: txs, n => connectCost G V tx n + connectAllCost G V txs (n + tx.body.outputs.val.length)

/-- The state of `connectTransactions` between two transactions. The ranges `ks` have the hash of
the block. -/
structure ConnectState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v b : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs₀ hs zs ks : List (Word × Nat)) (h : Word) (n : Nat) (t : CoinTable) (c : List Coin)
    (e : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551544#64) depth (connectAllWrites x v)
    (connectAllHolds x v b) new k heap
  /-- The function owns the coins, the ids and the slice. -/
  pool : Pool G.base S A (x + 18446744073709551544#64) (connectAllHolds x v b) (hs ++ zs) heap
  /-- It owns the hash. -/
  other : Pool G.base S A (x + 18446744073709551544#64) (connectAllHolds x v b) ks heap
  /-- These ranges are separate. -/
  off : ∀ s ∈ hs ++ zs, Away s ks
  /-- The coins are not in the slice. -/
  far : ∀ s ∈ hs, Away s zs
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n
  /-- The slice. -/
  spent : SpentAt G.base S heap h zs c e
  /-- All ranges are new or belong to the caller. -/
  fresh : ∀ s ∈ hs ++ zs, Fresh G.base A.mem heap (hs₀ ++ zs) s
  /-- The hash has not changed. -/
  same : ∀ s ∈ ks, Same s A.mem heap

/-- What the function keeps on its stack. The pointers to the transactions start at `d`. -/
structure ConnectKept (u : Nat → Word) (height len : Nat) (d p : Word) (m : Memory) : Prop where
  /-- The number of transactions. -/
  count : readLE m (u 4 + 18446744073709551592#64) 8 = BitVec.ofNat 64 len
  /-- The pointers. -/
  rows : readLE m (u 4 + 18446744073709551600#64) 8 = d
  /-- The view. -/
  view : readLE m (u 4 + 8#64) 8 = u 0
  /-- The block. -/
  block : readLE m (u 4 + 16#64) 8 = u 3
  /-- The pointer to the slice of spent coins. -/
  list : readLE m (u 4 + 24#64) 8 = u 1
  /-- The height of the block. -/
  at_ : readLE m (u 3 + 64#64) 4 = BitVec.ofNat 64 height
  /-- The map of the view. -/
  map : readLE m (u 0) 8 = p

set_option maxRecDepth 65536 in
/-- The loop connects the transactions from the number `i` on. The pointers to them start at
`d`. -/
theorem leads_connectEach {claim : (Nat → Word) → Memory → Prop}
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (rows : Pointers G.base S (BoxAt G.base S) d txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (d + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, Bounded tx) (few : txs.length < 2 ^ 31) (low : height < 2 ^ 31)
    (ready : Ready G S u start [(u 4 + 8#64, 24), (u 0 + 8#64, 32)] [(u 0, 8), (u 3 + 64#64, 4)]
      (G.deep + D) cost) (big : 72 ≤ D) (deep : G.deep + 816 ≤ depth)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (view : Shown (reads G.p) 8 (u 0, 8)) (block : Shown (reads G.p) 8 (u 3, 104)) (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (hs new : List (Word × Nat))
      (t : CoinTable) (c : List Coin) (n : Nat),
      i + j = txs.length →
    ConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) (u 3) depth new
      (k + connectAllCost G V (txs.drop i) n) p bs txs hs₀ hs zs ks (u 1) n t c
      (((txs.drop i).flatMap spentBy).length + e) heap → Midway G 64 u start q heap →
    ConnectKept u height txs.length d p heap →
    q 1 = BitVec.ofNat 64 i → q 0 = d → q 3 = BitVec.ofNat 64 txs.length →
    (∀ q g heap hs new t' c' n', n' = n + outCount (txs.drop i) →
      t.connectTxs? height (txs.drop i) = some (t', c') →
      ConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) (u 3) depth new k p bs txs hs₀ hs zs
        ks (u 1) n' t' (c ++ c') e heap → Midway G 64 u start q heap →
      ConnectKept u height txs.length d p heap →
      Leads G.p G.lib ⟨0x7bff99#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64CoinConnectAllBase, u, g₀, start, fs⟩ ws cost claim)) →
    (∀ q last hs new t' c' n', n' ≤ n + outCount (txs.drop i) →
      t.connectTxs? height (txs.drop i) = none → q 0 ≠ 0#64 →
      ConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) (u 3) depth new k p bs txs hs₀ hs zs
        ks (u 1) n' t' c' e last → claim q last) →
    Leads G.p G.lib ⟨0x7bff69#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CoinConnectAllBase, u, g₀, start, fs⟩ ws cost claim) := by
  induction j with
  | zero =>
    intro i q g heap hs new t c n eq state mid kept at1 at0 at3 done _
    obtain rfl : i = txs.length := by omega
    have code := state.code.coins
    xgo_run
    rw [ite_eq_left le_rfl]
    refine done _ _ _ hs new t [] n ?_ ?_ ?_ mid kept
    · simp [outCount]
    · simp [CoinTable.connectTxs?]
    · simpa [connectAllCost] using state
  | succ j ih =>
    intro i q g heap hs new t c n eq state mid kept at1 at0 at3 done lost
    have lt : i < txs.length := by omega
    have state' := state
    obtain ⟨code, now, pool, other, off, far, coins, spent, fresh, same⟩ := state
    obtain ⟨shown, own', box⟩ := rows.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    obtain ⟨sigs, scripts, merkle, sizes, code⟩ := code
    obtain ⟨count, table, saved, saved', list, at_, map⟩ := kept
    delta connectAllWrites connectAllHolds at *
    have ready' := ready
    xgo_resume 64
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    have here := at_bs i lt
    xgo_run 87
    simp only [index_eight]
    xgo_run
    have bound := small _ (List.getElem_mem lt)
    rw [List.drop_eq_getElem_cons lt] at done lost
    rw [List.drop_eq_getElem_cons lt, List.flatMap_cons, List.length_append, Nat.add_assoc] at spent
    refine leads_callConnect (i := i) (tx := txs[i]) (height := height) (n := n) (t := t) (c := c)
      (p := p) (h := u 1) (v := u 0) (e := ((txs.drop (i + 1)).flatMap spentBy).length + e) lib gl
      now pool other off far ⟨sigs, scripts, merkle, sizes, code⟩ coins spent here
      (List.getElem?_eq_getElem lt) bound.1 bound.2.1 bound.2.2.1 bound.2.2.2 low
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?high ?_ deep ?_ ?_ ?_ ?_ ?_ ?cheap ?_ view ?root ?_ ?onward
    case high =>
      simp only [↓readPut]
      exact height_low low
    case cheap =>
      rw [List.drop_eq_getElem_cons lt, connectAllCost]
      omega
    case root => simp only [readMemory]
    case onward =>
      xgo_next v heap' ⟨other, bytes, hs', t', c', coins, spent, pool, off, fresh', far, result⟩
      have kept : ConnectKept u height txs.length d p heap' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      have slot : readLE heap' (u 4 + 18446744073709551584#64) 8 = BitVec.ofNat 64 i := by
        simp only [readMemory]
      have number := kept.count
      have table := kept.rows
      replace fresh := fun s mem => Fresh.trace (fresh' s mem) fresh
      replace same : ∀ s ∈ ks, Same s start heap' := fun s mem => same_trans (same s mem)
        (bytes s mem)
      have code' : CoinCode G heap' := ⟨sigs, scripts, merkle, sizes, code⟩
      xgo_run
      cases step : t.connectTx? height txs[i] with
      | none =>
        rw [step] at result
        rw [ite_eq_right result]
        xgo_run
        xgo_return
        refine lost _ _ hs' new t' c' _ ?_ ?_ ?_
          ⟨code', now.cheaper ?_, pool, other, off, far, coins,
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
        xgo_run 73
        refine ih (i + 1) _ _ heap' hs' new t' _ _ (by omega) ⟨code', now.cheaper ?_, pool, other,
          off, far, coins, spent, fresh, same⟩ (by xgo_midway) kept ?_ ?_ ?_
            (fun q g last hs new t₂ c₂ N eq after state =>
              done q g last hs new t₂ (c₁ ++ c₂) N ?_ ?_ ?_)
            fun q last hs new t₂ c₂ N le after => lost q last hs new t₂ c₂ N ?_ ?_
        · rw [List.drop_eq_getElem_cons lt, connectAllCost]
          omega
        · simp only [↓readPut]
          exact (BitVec.ofNat_add i 1).symm
        · simp only [↓readPut]
        · simp only [↓readPut]
        · rw [eq, outCount, outCount, List.map_cons, List.sum_cons, ← Nat.add_assoc]
        · rw [CoinTable.connectTxs?, step, Option.bind_some, after]
          rfl
        · rwa [← List.append_assoc]
        · rw [outCount, List.map_cons, List.sum_cons, ← Nat.add_assoc]
          exact le
        · rw [CoinTable.connectTxs?, step, Option.bind_some, after]
          rfl
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
