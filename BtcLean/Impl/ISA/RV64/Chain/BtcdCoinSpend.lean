import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinLost
import BtcLean.Impl.ISA.RV64.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.RV64.Chain.BtcdSpentPush

/-!
  # Spending the inputs of a transaction in a coin view of btcd on RV64

  Checked claims:
  * `leads_spendEach`: the loop marks the coins as spent and appends them to the slice.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word} {m start heap : Memory}
  {n height : Nat} {p d x v h : Word} {hs zs ws new : List (Word × Nat)}
  {A : Activation} {depth k cost : Nat} {bs : List Word} {txs : List Tx}

/-- The state of `connectTransaction` between two inputs. The view has the entries of `t`. The
slice of spent coins has the coins `l` and room for `e` more. -/
structure SpendState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs zs : List (Word × Nat)) (h : Word) (n : Nat) (t : CoinTable) (l : List Coin) (e : Nat)
    (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551432#64) depth (connectWrites x) (connectHolds x v) new k
    heap
  /-- The function owns the coins, the ids and the slice. -/
  pool : Pool G S A (x + 18446744073709551432#64) (connectHolds x v) (hs ++ zs) heap
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n
  /-- The slice. -/
  spent : SpentAt G S heap h zs l e

/-- What the function keeps on its stack during the loop over the inputs. -/
structure SpendKept (u : Nat → Word) (height len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551432#64) 8 = u 1
  /-- The number of inputs. -/
  count : readLE m (u 2 + 18446744073709551520#64) 8 = BitVec.ofNat 64 len
  /-- The view. -/
  view : readLE m (u 2 + 8#64) 8 = u 10
  /-- The transaction. -/
  tx : readLE m (u 2 + 16#64) 8 = u 11
  /-- The height. -/
  at_ : readLE m (u 2 + 24#64) 4 = BitVec.ofNat 64 height
  /-- The pointer to the slice of spent coins. -/
  list : readLE m (u 2 + 32#64) 8 = u 13
  /-- The map of the view. -/
  map : readLE m (u 10) 8 = p

/-- What the function has in its registers before the input with the number `i`. The pointers to
the inputs start at `d`. -/
structure SpendSlots (u : Nat → Word) (height len : Nat) (d p : Word) (i : Nat) (q : Nat → Word)
    (m : Memory) : Prop extends SpendKept u height len p m where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551432#64
  /-- The goroutine. -/
  thread : q 27 = u 27
  /-- The number of inputs. -/
  size : q 5 = BitVec.ofNat 64 len
  /-- The number of the next input. -/
  index : q 7 = BitVec.ofNat 64 i
  /-- The place of its pointer. -/
  next : q 6 = d + BitVec.ofNat 64 (8 * i)
  /-- The view. -/
  at10 : q 10 = u 10
  /-- The transaction. -/
  at11 : q 11 = u 11
  /-- The height. -/
  at12 : q 12 = BitVec.ofNat 64 height
  /-- The slice of spent coins. -/
  at13 : q 13 = u 13

/-- The slots stay while their memory does. -/
theorem SpendKept.same {len : Nat} (h : SpendKept u height len p m)
    (same : ∀ s ∈ connectSlots (u 2) (u 10), Same s m heap) : SpendKept u height len p heap := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at same
  obtain ⟨one, two, -, three, four⟩ := same
  exact ⟨(one.read (by region)).trans h.back, (two.read (by region)).trans h.count,
    (three.read (by region)).trans h.view, (three.read (by region)).trans h.tx,
    (three.read (by region)).trans h.at_, (three.read (by region)).trans h.list,
    (four.read (by region)).trans h.map⟩

variable {post : State → Prop} {o : OutPoint} {a : Word} {c : CoinEntry} {t : CoinTable}
  {l : List Coin} {i e len : Nat} {q : Nat → Word}

set_option maxRecDepth 65536 in
/-- The loop marks the entry at `a` and goes to the next input. -/
theorem leads_spendNext
    (state : SpendState G S V A (u 2) (u 10) depth new k p bs txs hs zs (u 13) n t l e m)
    (low : height < 2 ^ 31) (far : ∀ s ∈ hs, Away s zs) (entry : t.entry o = some c)
    (found : FoundCoin G S V m p bs txs hs t n o a) (kept : SpendKept u height len p m)
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32))
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551432#64, 184))
    (slot : readLE m (u 2 + 18446744073709551512#64) 8 = BitVec.ofNat 64 i)
    (place : readLE m (u 2 + 18446744073709551592#64) 8 = d + BitVec.ofNat 64 (8 * i))
    (top : r 2 = u 2 + 18446744073709551432#64) (thread : r 27 = u 27) (at5 : r 5 = a)
    (at6 : r 6 = u 13)
    (next : ∀ q heap,
      SpendState G S V A (u 2) (u 10) depth new k p bs txs hs zs (u 13) n (t.spend o) l e heap →
      SpendSlots u height len d p (i + 1) q heap → Leads G.p G.lib ⟨0x2f2558#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f267c#64, r, m⟩ post := by
  unfold FoundCoin at found
  rw [entry] at found
  obtain ⟨mem, here, set⟩ := found
  refine leads_then (at_ := 0x2f2542#64) (out := fun q heap =>
    (q 2 = r 2 ∧ q 27 = r 27 ∧ q 6 = r 6) ∧ Changes [(a, 40)] m heap ∧
      CoinEntryAt G S heap a c.spend) (leads_spendMark state.code.coins here at5) ?_
  intro q heap ⟨⟨top', thread', at6'⟩, stores, here'⟩ frozen
  have code := state.code.frozen frozen
  have clear := state.pool.away _ (List.mem_append_left _ mem)
  have one : Same (u 2 + 18446744073709551432#64, 184) m heap := by region
  have two : Same (u 2 + 8#64, 32) m heap := by region
  have three : Same (u 10, 8) m heap := by region
  have kept := kept.same (heap := heap) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> region)
  replace slot := (one.read (by region)).trans slot
  replace place := (one.read (by region)).trans place
  have coins := set heap c.spend (fun s one off => same_off stores (away_cons off away_nil)) here'
  rw [← CoinTable.spend_entry entry] at coins
  have spent := state.spent.same (heap := heap) fun s one => same_off stores
    (away_cons (far _ mem s one).symm away_nil)
  obtain ⟨now, pool⟩ := state.now.commit state.pool (stores.mono (by simp [mem]))
  have back : SpendState G S V A (u 2) (u 10) depth new k p bs txs hs zs (u 13) n (t.spend o) l e
      heap := ⟨code, now, pool, coins, spent⟩
  have kept' := kept
  obtain ⟨-, count, view, tx, at_, list, -⟩ := kept'
  have code := code.coins
  rw [top] at top'
  clear one two three stores
  go_run 0xd8
  refine next _ _ back ⟨kept, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [↓readPut]
  · exact (BitVec.ofNat_add i 1).symm
  · rw [Nat.mul_succ, BitVec.ofNat_add]
  · exact signed_height low

set_option maxRecDepth 65536 in
/-- The loop spends the inputs from the number `i` on. -/
theorem leads_spendEach {xs : List SegwitInput} {e : Nat} {claim : (Nat → Word) → Memory → Prop}
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (ins : Pointers G S (InputAt G S) d xs)
    (few : xs.length < 2 ^ 31) (low : height < 2 ^ 31) (link : (u 1).toNat % 2 = 0)
    (thread : u 27 = G.thread) (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551432#64, 184))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32))
    (view : Shown G.p.readable 8 (u 10, 8))
    (away : Away (u 2 + 18446744073709551432#64, 184) [(u 2 + 8#64, 32), (u 10, 8)])
    (away' : Away (u 2 + 8#64, 32) [(u 10, 8)]) (far : ∀ s ∈ hs, Away s zs) (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory) (t : CoinTable) (l : List Coin),
      i + j = xs.length →
    SpendState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 10) depth new k p bs txs hs zs (u 13) n t l
      (j + e) heap →
    SpendSlots u height xs.length d p i q heap →
    (∀ q heap, (∀ x ∈ xs.drop i, (t.entry x.input.prevout).isSome) →
      SpendState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 10) depth new k p bs txs hs zs (u 13) n
        (t.spendAll ((xs.drop i).map (·.input.prevout)))
        (l ++ t.taken ((xs.drop i).map (·.input.prevout))) e heap →
      SpendSlots u height xs.length d p xs.length q heap →
      Leads G.p G.lib ⟨0x2f26de#64, q, heap⟩
        (Returned G ⟨btcdRV64CoinConnectBase, u, start⟩ ws cost claim)) →
    (∀ q last t' l', (¬∀ x ∈ xs.drop i, (t.entry x.input.prevout).isSome) → q 10 ≠ 0#64 →
      Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551432#64)
        (connectHolds (u 2) (u 10)) (hs ++ zs) last →
      BlockCoins G S V last p bs txs hs t' n → SpentAt G S last (u 13) zs l' e → claim q last) →
    Leads G.p G.lib ⟨0x2f2558#64, q, heap⟩
      (Returned G ⟨btcdRV64CoinConnectBase, u, start⟩ ws cost claim) := by
  induction j with
  | zero =>
    intro i q heap t l eq state slots done _
    obtain rfl : i = xs.length := by omega
    have code := state.code.coins
    have at5 := slots.size
    have at7 := slots.index
    go_run
    rw [ite_eq_left le_rfl]
    refine done _ _ ?_ ?_ slots
    · simp
    · simpa [CoinTable.spendAll, CoinTable.taken] using state
  | succ j ih =>
    intro i q heap t l eq state slots done lost
    have state' := state
    obtain ⟨code, now, pool, coins, spent⟩ := state
    have slots' := slots
    obtain ⟨⟨back, count, saved, saved', at_, list, map⟩, top, thread', at5, at7, at6, at10, at11,
      at12, at13⟩ := slots
    delta connectWrites connectHolds at *
    have lt : i < xs.length := by omega
    obtain ⟨shown, own, input⟩ := ins.at_ lt
    obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    generalize at_a : d + BitVec.ofNat 64 (8 * i) = a at *
    have still := now.world.still
    have skirts := now.skirts
    have shown' := input.shown
    have own' := input.own
    go_run
    refine leads_findCoin lib.maps (now.input own') (pool.input own') (t := t) (n := n)
      (o := xs[i].input.prevout) (bs := bs) (txs := txs) ?coins ?type ?stores ?link ?top ?thread
      deep ?sub ?use ?inner ?own ?shown ?key ?far ?next
    case coins =>
      refine coins.same lib.maps fun s mem => pool.same
        (w := [(u 2 + 18446744073709551432#64, 184)]) ?_ ?_ s (List.mem_append_left _ mem) <;>
          go_side
    case key => exact input.key (now.stores (by region)).world.still
    case next =>
      clear pool coins
      go_next v heap' ⟨pool, bytes, coins, slot, c, value, found⟩
      replace pool := pool.less (qs := connectHolds (u 2) (u 10)) (by region)
      replace now := now.less (d := depth) (w' := connectWrites (u 2))
        (l' := connectHolds (u 2) (u 10)) (n' := new) (by region) (by region)
        (fun s mem => ⟨s, mem, .refl⟩) le_rfl (Nat.le_refl k)
      have kept : SpendKept u height xs.length p heap' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      have spent := spent.same fun s mem => bytes s (List.mem_append_right _ mem)
      have slot' : readLE heap' (u 2 + 18446744073709551512#64) 8 = BitVec.ofNat 64 i := by
        simp only [readMemory]
      have place : readLE heap' (u 2 + 18446744073709551592#64) 8 = a := by
        simp only [readMemory]
      have here : readLE heap' (u 2 + 18446744073709551528#64) 8 = S.data a := by
        simp only [readMemory]
      go_run
      rw [List.drop_eq_getElem_cons lt] at done lost
      cases entry : t.entry xs[i].input.prevout with
      | none =>
        unfold FoundCoin at found
        rw [entry] at found
        rw [ite_eq_left found]
        refine leads_coinLost lib.rt lib.errors gl.outPoint jumps code sanity (o := S.data a) now
          pool deep cheap frame away ?_ ?_ link thread ?_ ?_ ?_ ?_ fun q last some same pool =>
            lost q last t l ?_ some pool (coins.same lib.maps fun s mem =>
              same s (List.mem_append_left _ mem)) ((spent.same fun s mem =>
                same s (List.mem_append_right _ mem)).fewer (by omega))
        · region
        · region
        · simp only [↓readPut]
        · simp only [↓readPut]
        · exact kept.back
        · exact here
        · intro all
          have := all _ (.head _)
          rw [entry] at this
          cases this
      | some e' =>
        obtain ⟨mem, here', -⟩ : (c, 40) ∈ hs ∧ CoinEntryAt G S heap' c e' ∧ _ := by
          have := found
          unfold FoundCoin at this
          rwa [entry] at this
        rw [ite_eq_right here'.some]
        have go_on (q : Nat → Word) (last : Memory)
            (state : SpendState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 10) depth new k p bs txs hs
              zs (u 13) n t (l ++ [e'.coin]) (j + e) last) (same : ∀ s ∈ hs, Same s heap' last)
            (kept : SpendKept u height xs.length p last)
            (slot : readLE last (u 2 + 18446744073709551512#64) 8 = BitVec.ofNat 64 i)
            (place : readLE last (u 2 + 18446744073709551592#64) 8 = a)
            (top : q 2 = u 2 + 18446744073709551432#64) (thread : q 27 = u 27) (at5 : q 5 = c)
            (at6 : q 6 = u 13) : Leads G.p G.lib ⟨0x2f267c#64, q, last⟩
              (Returned G ⟨btcdRV64CoinConnectBase, u, start⟩ ws cost claim) := by
          refine leads_spendNext state low far entry (found.same same) kept args frame slot
            (place.trans at_a.symm) top thread at5 at6 fun q heap state slots =>
              ih (i + 1) q heap _ _ (by omega) state slots (fun q heap all state slots =>
                done q heap ?_ ?_ slots) fun q last t' l' no => lost q last t' l' fun all => no ?_
          · refine List.forall_mem_cons.mpr ⟨by rw [entry]; rfl, fun x mem => ?_⟩
            rw [← CoinTable.entry_spend (o := xs[i].input.prevout)]
            exact all x mem
          · rw [CoinTable.taken_spend, List.append_assoc] at state
            rw [List.map_cons, CoinTable.taken, List.filterMap_cons, entry]
            exact state
          · intro x mem
            rw [CoinTable.entry_spend]
            exact all x (.tail _ mem)
        go_run
        rcases spent with ⟨none, rfl⟩ | ⟨y, N, rfl, slice⟩
        · rw [ite_eq_left none]
          refine go_on _ _ ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool,
            coins, .inl ⟨none, rfl⟩⟩ (fun _ _ => same_refl) kept slot' place ?_ ?_ ?_ ?_
          all_goals simp only [↓readPut]
          exact thread.symm
        · rw [ite_eq_right slice.some]
          rw [show j + 1 + e = j + e + 1 by omega] at slice
          refine leads_then (at_ := 0x2f267c#64) (out := SpentPushed G S _ (u 2) (u 10) depth new hs
            k (u 13) y (l ++ [e'.coin]) (j + e) N heap' c) (leads_spentPush lib.rt gl.spent jumps
              code now pool.split.1 pool.split.2 far deep frame args away away' mem here' slice ?_
              ?_ ?_ ?_ ?_) ?_
          case refine_6 =>
            intro q last pushed frozen
            have code : CoinCode G.p heap' :=
              ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
            have slots := pushed.slots
            refine go_on q last ⟨code.frozen frozen, pushed.now, pushed.pool.join pushed.other,
              coins.same lib.maps pushed.bytes, .inr ⟨y, N, rfl, pushed.slice⟩⟩ pushed.bytes
              (kept.same slots) (.trans ?_ slot') (.trans ?_ place) pushed.top
              (pushed.thread.trans thread.symm) pushed.entry pushed.header
            · exact (slots _ (.tail _ (.head _))).read (by region)
            · exact (slots _ (.tail _ (.tail _ (.head _)))).read .refl
          case refine_5 => exact kept.list
          all_goals simp only [↓readPut]
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
