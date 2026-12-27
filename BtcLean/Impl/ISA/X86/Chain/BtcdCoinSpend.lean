import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinSpend
import BtcLean.Impl.ISA.X86.Chain.BtcdCoinLost
import BtcLean.Impl.ISA.X86.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.X86.Chain.BtcdSpentPush
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # Spending the inputs of a transaction in a coin view of btcd on x86-64

  Checked claims:
  * `leads_spendEach`: the loop marks the coins as spent and appends them to the slice.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinEntryAt CoinMapView FoundCoin Given
  InputAt Now Pointers Pool SpentAt same_off)
open BtcLean.Impl.ISA.RV64.Chain (connectWrites)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word} {m start heap : Memory}
  {n height : Nat} {p d x v h : Word} {hs zs ws new : List (Word × Nat)}
  {A : Activation} {depth k cost D : Nat} {bs : List Word} {txs : List Tx}
  {g g₀ : Flags} {fs : Word}

/-- The state of `connectTransaction` between two inputs. The view has the entries of `t`. The
slice of spent coins has the coins `l` and room for `e` more. -/
structure SpendState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs zs : List (Word × Nat)) (h : Word) (n : Nat) (t : CoinTable) (l : List Coin) (e : Nat)
    (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551432#64) depth (connectWrites x) (connectHolds x v) new
    k heap
  /-- The function owns the coins, the ids and the slice. -/
  pool : Pool G.base S A (x + 18446744073709551432#64) (connectHolds x v) (hs ++ zs) heap
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n
  /-- The slice. -/
  spent : SpentAt G.base S heap h zs l e

/-- What the function keeps on its stack during the loop over the inputs. The pointers to the
inputs start at `d`. -/
structure SpendKept (u : Nat → Word) (height len : Nat) (d p : Word) (m : Memory) : Prop where
  /-- The number of inputs. -/
  count : readLE m (u 4 + 18446744073709551512#64) 8 = BitVec.ofNat 64 len
  /-- The pointers. -/
  ins : readLE m (u 4 + 18446744073709551584#64) 8 = d
  /-- The view. -/
  view : readLE m (u 4 + 8#64) 8 = u 0
  /-- The transaction. -/
  tx : readLE m (u 4 + 16#64) 8 = u 3
  /-- The height. -/
  at_ : readLE m (u 4 + 24#64) 4 = BitVec.ofNat 64 height
  /-- The pointer to the slice of spent coins. -/
  list : readLE m (u 4 + 32#64) 8 = u 7
  /-- The map of the view. -/
  map : readLE m (u 0) 8 = p

/-- What the function has in its registers before the input with the number `i`. -/
structure SpendSlots (u : Nat → Word) (height len : Nat) (d p : Word) (i : Nat) (q : Nat → Word)
    (m : Memory) : Prop extends SpendKept u height len d p m where
  /-- The number of inputs. -/
  size : q 2 = BitVec.ofNat 64 len
  /-- The number of the next input. -/
  index : q 8 = BitVec.ofNat 64 i
  /-- The pointers to the inputs. -/
  at6 : q 6 = d
  /-- The view. -/
  at0 : q 0 = u 0
  /-- The transaction. -/
  at3 : q 3 = u 3
  /-- The height. -/
  at1 : q 1 = BitVec.ofNat 64 height
  /-- The slice of spent coins. -/
  at7 : q 7 = u 7

/-- The slots stay while their memory does. -/
theorem SpendKept.same {len : Nat} (h : SpendKept u height len d p m)
    (same : ∀ s ∈ connectSlots (u 4) (u 0), Same s m heap) : SpendKept u height len d p heap := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at same
  obtain ⟨one, two, three, four⟩ := same
  exact ⟨(one.read (by region)).trans h.count, (two.read .refl).trans h.ins,
    (three.read (by region)).trans h.view, (three.read (by region)).trans h.tx,
    (three.read (by region)).trans h.at_, (three.read (by region)).trans h.list,
    (four.read (by region)).trans h.map⟩

variable {post : State → Prop} {o : OutPoint} {a : Word} {c : CoinEntry} {t : CoinTable}
  {l : List Coin} {i e len : Nat} {q : Nat → Word}

set_option maxRecDepth 65536 in
/-- The loop marks the entry at `a` and goes to the next input. -/
theorem leads_spendNext
    (state : SpendState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) depth new k p bs txs hs zs (u 7) n
      t l e m)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 0, 8)] (G.deep + D) cost) (big : 184 ≤ D)
    (mid : Midway G 176 u start r m) (low : height < 2 ^ 31)
    (far : ∀ s ∈ hs, Away s zs) (entry : t.entry o = some c)
    (found : FoundCoin G.base S V m p bs txs hs t n o a) (kept : SpendKept u height len d p m)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32))
    (slot : readLE m (u 4 + 18446744073709551504#64) 8 = BitVec.ofNat 64 i)
    (at2 : r 2 = a) (at8 : r 8 = u 7)
    (next : ∀ q g heap,
      SpendState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) depth new k p bs txs hs zs (u 7) n
        (t.spend o) l e heap → Midway G 176 u start q heap →
      SpendSlots u height len d p (i + 1) q heap →
      Leads G.p G.lib ⟨0x7bfce6#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7bfe4a#64, r, g, m, fs⟩ post := by
  unfold FoundCoin at found
  rw [entry] at found
  obtain ⟨mem, here, set⟩ := found
  refine leads_then (at_ := 0x7bfcb4#64) (out := fun q heap =>
    Midway G 176 u start q heap ∧ q 8 = r 8 ∧ Changes [(a, 40)] m heap ∧
      CoinEntryAt G.base S heap a c.spend) (leads_spendMark state.code.coins ready big mid here
        (state.pool.away _ (List.mem_append_left _ mem)) at2) ?_
  clear mid
  intro q g heap ⟨mid, at8', stores, here'⟩ frozen
  have code := state.code.frozen frozen
  have clear := state.pool.away _ (List.mem_append_left _ mem)
  have one : Same (u 4 + 18446744073709551432#64, 184) m heap := by region
  have two : Same (u 4 + 8#64, 32) m heap := by region
  have three : Same (u 0, 8) m heap := by region
  have kept := kept.same (heap := heap) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> region)
  replace slot := (one.read (by region)).trans slot
  have coins := set heap c.spend (fun s one off => same_off stores (away_cons off away_nil)) here'
  rw [← CoinTable.spend_entry entry] at coins
  have spent := state.spent.same (heap := heap) fun s one => same_off stores
    (away_cons (far _ mem s one).symm away_nil)
  obtain ⟨now, pool⟩ := state.now.commit state.pool (stores.mono (by simp [mem]))
  have state' : SpendState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) depth new k p bs txs hs zs (u 7)
      n (t.spend o) l e heap := ⟨code, now, pool, coins, spent⟩
  have kept' := kept
  obtain ⟨count, ins, view, tx, at_, list, -⟩ := kept'
  have code := code.coins
  rw [at8] at at8'
  clear one two three stores
  delta connectWrites connectHolds at *
  xgo_resume 176
  xgo_run 262
  refine next _ _ _ state' (by xgo_midway) ⟨kept, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [↓readPut]
  · exact (BitVec.ofNat_add i 1).symm
  · exact height_low low

set_option maxRecDepth 65536 in
/-- The loop spends the inputs from the number `i` on. -/
theorem leads_spendEach {xs : List SegwitInput} {e : Nat} {claim : (Nat → Word) → Memory → Prop}
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (ins : Pointers G.base S (InputAt G.base S) d xs)
    (few : xs.length < 2 ^ 31) (low : height < 2 ^ 31)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 0, 8)] (G.deep + D) cost) (big : 184 ≤ D)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32))
    (view : Shown (reads G.p) 8 (u 0, 8)) (far : ∀ s ∈ hs, Away s zs) (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (t : CoinTable) (l : List Coin),
      i + j = xs.length →
    SpendState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) depth new k p bs txs hs zs (u 7) n t l
      (j + e) heap → Midway G 176 u start q heap →
    SpendSlots u height xs.length d p i q heap →
    (∀ q g heap, (∀ x ∈ xs.drop i, (t.entry x.input.prevout).isSome) →
      SpendState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) depth new k p bs txs hs zs (u 7) n
        (t.spendAll ((xs.drop i).map (·.input.prevout)))
        (l ++ t.taken ((xs.drop i).map (·.input.prevout))) e heap →
      Midway G 176 u start q heap → SpendSlots u height xs.length d p xs.length q heap →
      Leads G.p G.lib ⟨0x7bfecf#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64CoinConnectBase, u, g₀, start, fs⟩ ws cost claim)) →
    (∀ q last t' l', (¬∀ x ∈ xs.drop i, (t.entry x.input.prevout).isSome) → q 0 ≠ 0#64 →
      Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551432#64)
        (connectHolds (u 4) (u 0)) (hs ++ zs) last →
      BlockCoins G.base S V last p bs txs hs t' n → SpentAt G.base S last (u 7) zs l' e →
      claim q last) →
    Leads G.p G.lib ⟨0x7bfce6#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CoinConnectBase, u, g₀, start, fs⟩ ws cost claim) := by
  induction j with
  | zero =>
    intro i q g heap t l eq state mid slots done _
    obtain rfl : i = xs.length := by omega
    have code := state.code.coins
    have at2 := slots.size
    have at8 := slots.index
    xgo_run
    rw [ite_eq_left le_rfl]
    refine done _ _ _ ?_ ?_ mid slots
    · simp
    · simpa [CoinTable.spendAll, CoinTable.taken] using state
  | succ j ih =>
    intro i q g heap t l eq state mid slots done lost
    have state' := state
    obtain ⟨code, now, pool, coins, spent⟩ := state
    have slots' := slots
    obtain ⟨⟨count, ins', saved, saved', at_, list, map⟩, at2, at8, at6, at0, at3, at1, at7⟩ :=
      slots
    delta connectWrites connectHolds at *
    have lt : i < xs.length := by omega
    obtain ⟨shown, own, input⟩ := ins.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    obtain ⟨sigs, scripts, merkle, sizes, code⟩ := code
    have ready' := ready
    xgo_resume 176
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    have shown' : Shown (reads G.p) 8 _ := input.shown
    have own' := input.own
    xgo_run 280
    simp only [index_eight]
    xgo_run
    refine leads_findCoin lib.maps (now.input own') (pool.input own') (t := t) (n := n)
      (o := xs[i].input.prevout) (bs := bs) (txs := txs) coins ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      deep ?_ ?_ ?_ ?_ ?_ ?key ?_ ?onward
    case key => exact input.key (now.stores (by region)).world.still
    case onward =>
      clear pool coins
      xgo_next v heap' ⟨pool, bytes, coins, slot, c, value, found⟩
      replace pool := pool.less (qs := connectHolds (u 4) (u 0)) (by region)
      replace now := now.less (d := depth) (w' := connectWrites (u 4))
        (l' := connectHolds (u 4) (u 0)) (n' := new) (by region) (by region)
        (fun s mem => ⟨s, mem, .refl⟩) le_rfl (Nat.le_refl k)
      have kept : SpendKept u height xs.length d p heap' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      have spent := spent.same fun s mem => bytes s (List.mem_append_right _ mem)
      have slot' : readLE heap' (u 4 + 18446744073709551504#64) 8 = BitVec.ofNat 64 i := by
        simp only [readMemory]
      have here : readLE heap' (u 4 + 18446744073709551520#64) 8 =
          S.data (d + BitVec.ofNat 64 (8 * i)) := by
        simp only [readMemory]
      xgo_run
      rw [List.drop_eq_getElem_cons lt] at done lost
      cases entry : t.entry xs[i].input.prevout with
      | none =>
        unfold FoundCoin at found
        rw [entry] at found
        rw [ite_eq_left found]
        refine leads_coinLost lib.rt lib.errors gl.outPoint code ready' big (by xgo_midway)
          (o := S.data (d + BitVec.ofNat 64 (8 * i))) now pool deep cheap ?_ ?_ here
          fun q last some same pool => lost q last t l ?_ some pool (coins.same lib.maps
            fun s mem => same s (List.mem_append_left _ mem)) ((spent.same fun s mem =>
              same s (List.mem_append_right _ mem)).fewer (by omega))
        · region
        · region
        · intro all
          have := all _ (.head _)
          rw [entry] at this
          cases this
      | some e' =>
        obtain ⟨mem, here', -⟩ : (c, 40) ∈ hs ∧ CoinEntryAt G.base S heap' c e' ∧ _ := by
          have := found
          unfold FoundCoin at this
          rwa [entry] at this
        rw [ite_eq_right here'.some]
        have go_on (q : Nat → Word) (g : Flags) (last : Memory)
            (state : SpendState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 0) depth new k p bs txs hs
              zs (u 7) n t (l ++ [e'.coin]) (j + e) last) (mid : Midway G 176 u start q last)
            (same : ∀ s ∈ hs, Same s heap' last) (kept : SpendKept u height xs.length d p last)
            (slot : readLE last (u 4 + 18446744073709551504#64) 8 = BitVec.ofNat 64 i)
            (at2 : q 2 = c) (at8 : q 8 = u 7) : Leads G.p G.lib ⟨0x7bfe4a#64, q, g, last, fs⟩
              (Returned G ⟨btcdAMD64CoinConnectBase, u, g₀, start, fs⟩ ws cost claim) := by
          refine leads_spendNext state ready' big mid low far entry (found.same same) kept args slot
            at2 at8 fun q g heap state mid slots => ih (i + 1) q g heap _ _ (by omega) state mid
              slots (fun q g heap all state mid slots => done q g heap ?_ ?_ mid slots)
              fun q last t' l' no => lost q last t' l' fun all => no ?_
          · refine List.forall_mem_cons.mpr ⟨by rw [entry]; rfl, fun x mem => ?_⟩
            rw [← CoinTable.entry_spend (o := xs[i].input.prevout)]
            exact all x mem
          · rw [CoinTable.taken_spend, List.append_assoc] at state
            rw [List.map_cons, CoinTable.taken, List.filterMap_cons, entry]
            exact state
          · intro x mem
            rw [CoinTable.entry_spend]
            exact all x (.tail _ mem)
        xgo_run 331
        rcases spent with ⟨none, rfl⟩ | ⟨y, N, rfl, slice⟩
        · rw [ite_eq_left none]
          refine go_on _ _ _ ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, coins,
            .inl ⟨none, rfl⟩⟩ (by xgo_midway) (fun _ _ _ _ => rfl) kept slot' ?_ ?_
          all_goals simp only [↓readPut]
        · rw [ite_eq_right slice.some]
          rw [show j + 1 + e = j + e + 1 by omega] at slice
          refine leads_then (at_ := 0x7bfe4a#64) (out := SpentPushed G S u start ws cost depth new
            hs k (u 7) y (l ++ [e'.coin]) (j + e) N heap' c) (leads_spentPush lib.rt gl.spent code
              ready' big (by xgo_midway) now pool.split.1 pool.split.2 far deep args mem here' slice
              ?_ ?_ kept.list) fun q g last pushed frozen => ?_
          · simp only [↓readPut]
          · simp only [↓readPut]
          · have code : CoinCode G heap' := ⟨sigs, scripts, merkle, sizes, code⟩
            have slots := pushed.slots
            refine go_on q g last ⟨code.frozen frozen, pushed.now, pushed.pool.join pushed.other,
              coins.same lib.maps pushed.bytes, .inr ⟨y, N, rfl, pushed.slice⟩⟩ pushed.mid
              pushed.bytes (kept.same slots) (.trans ?_ slot') pushed.entry pushed.header
            exact (slots _ (.head _)).read (by region)
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
