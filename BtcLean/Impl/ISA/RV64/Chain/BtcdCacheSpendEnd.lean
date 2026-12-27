import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockRules.CoinCache
import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheSpentPush
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsDelete
import BtcLean.Impl.ISA.RV64.Chain.Go.MapSlice

/-!
  # The end of a spend in btcd's coin cache on RV64

  `addTxIn` marks the entry as spent. It removes a fresh entry from the cache, because the
  database does not have the coin.

  Checked claims:
  * `leads_cacheSpendEnd`: the end of `addTxIn` consumes the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S S' : Given} {W : CoinMapView} {r u : Nat → Word} {m start : Memory}
  {t : CoinTable} {n D depth k cost : Nat} {a v : Word} {ms es ks ws new : List (Word × Nat)}
  {f : List (BitVec 8) → Option Word} {o : OutPoint} {e : CoinEntry}
  {claim : (Nat → Word) → Memory → Prop}

/-- The flag of a spent entry. -/
private theorem flag_spent (e : CoinEntry) :
    BitVec.ofNat 64 (flagByte e) &&& 2#64 = 0#64 ↔ e.spent = false := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

/-- btcd marks an entry that is not spent with two more flags. -/
private theorem flag_marked (e : CoinEntry) (old : e.spent = false) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e) ||| 6#64)) =
      BitVec.ofNat 64 (flagByte { e with spent := true, modified := true }) := by
  obtain ⟨coin, spent, modified, fresh⟩ := e
  subst old
  simp only [flagByte]
  cases coin.provenance.coinbase <;> cases modified <;> cases fresh <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- The flag of a fresh entry. -/
private theorem flag_fresh (e : CoinEntry) :
    BitVec.ofNat 64 (flagByte e) &&& 8#64 = 0#64 ↔ e.fresh = false := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

set_option maxRecDepth 65536 in
/-- The entry at `a` has the flags of `e`, which is already spent. -/
private theorem leads_cacheSpendFresh (lib : MapSliceLibrary G W D)
    (cache : Linked G.p BtcdCacheRV64.image m)
    (jumps : Linked G.p BtcdJumpsRV64.image m)
    (now : Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64) depth
      (cacheSpendHolds (u 2) v) (cacheSpendHolds (u 2) v) new k m)
    (pool : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
      (cacheSpendHolds (u 2) v) ms m)
    (other : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
      (cacheSpendHolds (u 2) v) ks m)
    (apart : ∀ s ∈ ms, Away s ks) (deep : D ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551392#64, 224))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (v + 88#64, 8))
    (away : Away (u 2 + 18446744073709551392#64, 224) [(u 2 + 8#64, 24), (v + 88#64, 8)])
    (db : Shown G.p.readable 8 (v, 8)) (shown : Shown G.p.readable 8 (u 11, 36))
    (own : Within S.I (u 11, 36)) (key : keyAt S.start (u 11) 36 = spendKey o)
    (mem : (a, 40) ∈ ks) (entries : ∀ s ∈ es, s ∈ ks)
    (entry : CoinEntryAt G S' m a e)
    (coins : CoinsAt G S' W m (v + 24#64) ms es f t n)
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (top : r 2 = u 2 + 18446744073709551392#64) (thread : r 27 = G.thread) (at5 : r 5 = a)
    (back : readLE m (u 2 + 18446744073709551392#64) 8 = u 1)
    (self : readLE m (u 2 + 8#64) 8 = v) (input : readLE m (u 2 + 16#64) 8 = u 11)
    (slot : readLE m (u 2 + 18446744073709551592#64) 8 = a)
    (finish : ∀ q last ms' f', q 10 = 0#64 → q 11 = 0#64 → Still S.I S.start last →
      (∀ s ∈ ks, Same s m last) → (∀ s ∈ ms', Away s ks) →
      (∀ s ∈ ms', Fresh G start last ms s) →
      Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
        (cacheSpendHolds (u 2) v) (ms' ++ ks) last →
      CoinsAt G S' W last (v + 24#64) ms' es f'
        (if e.fresh then Function.update t o none else t) n →
      claim q last) :
    Leads G.p G.lib ⟨0x2f07d8#64, r, m⟩
      (Returned G ⟨btcdRV64CacheSpendBase, u, start⟩ ws cost claim) := by
  delta cacheSpendHolds at *
  have still := now.world.still
  have skirts := now.skirts
  have cells := entry.cells
  have clear := other.away _ mem
  have flags := entry.flags
  by_cases fresh : e.fresh = true
  case neg =>
    have zero : BitVec.ofNat 64 (flagByte e) &&& 8#64 = 0#64 :=
      (flag_fresh e).mpr (by simpa using fresh)
    go_run
    rw [ite_eq_left zero]
    go_run
    go_return
    refine finish _ _ ms f (by simp only [↓readPut]) (by simp only [↓readPut]) still
      (fun _ _ => fun _ _ => rfl) apart (pool.fresh start) (pool.join other) ?_
    rw [ite_eq_right fresh]
    exact coins
  case pos =>
    have one : BitVec.ofNat 64 (flagByte e) &&& 8#64 ≠ 0#64 := fun h =>
      absurd ((flag_fresh e).mp h) (by simp [fresh])
    have bytes : keyAt m (u 11) 36 = spendKey o :=
      (key_same fun x hit => still x (own x hit)).trans key
    go_run
    rw [ite_eq_right one]
    go_run
    refine leads_sliceDelete (b := spendKey o) lib now pool other apart (f := f) (n := n) ?holds
      ?stores ?link ?top ?thread ?deep ?sub ?use ?inner ?key ?code ?linked ?spill ?rest
    case holds =>
      refine lib.same coins.map (pool.same
        (w := [(u 2 + 18446744073709551392#64, 224)]) ?_ ?_)
      · go_side
      · go_side
    case code => assumption
    case linked => assumption
    case spill => go_side
    case key =>
      refine .trans ?_ bytes
      refine keyAt_copy (copy_halves (n := 9) fun k lt => ?_)
      interval_cases k <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, readMemory,
        BitVec.add_zero] <;> exact half_copied _ _
    case rest =>
      go_next q heap ⟨others, same', ms', ⟨maps, away', new'⟩, holds⟩
      go_run
      go_return
      have store : Changes [(v + 88#64, 8)] heap (Btcd.RiscV.storeLE 8 heap (v + 88#64)
          (readLE m (v + 88#64) 8 - (readLE heap (a + 24#64) 8 + 40#64))) := by region
      generalize Btcd.RiscV.storeLE 8 heap (v + 88#64)
        (readLE m (v + 88#64) 8 - (readLE heap (a + 24#64) 8 + 40#64)) = last at *
      obtain ⟨after, both⟩ := now.commit (maps.join others) (store.mono (by simp))
      have off : ∀ s ∈ ks, Same s m last := fun s mem => same_trans (same' s mem)
        (same_off store fun x one => by
          obtain rfl := List.mem_singleton.mp one
          exact others.away s mem _ (by simp))
      refine finish _ _ ms' (Function.update f (spendKey o) none) (by simp only [↓readPut])
        (by simp only [↓readPut])
        after.world.still off away' (fun s mem => (new' s mem).last (both.split.1.held s mem))
        both ?_
      rw [ite_eq_left fresh]
      refine coins.delete (lib.same holds fun s mem => same_off store fun x one => ?_)
        (fun s mem => off s (entries s mem)) fun s mem x one => away' s mem x (entries x one)
      obtain rfl := List.mem_singleton.mp one
      exact maps.away s mem _ (by simp)
    all_goals first | (simp only [↓readPut]; done) | go_side

/-- The end of `addTxIn` consumes the entry: it marks a new entry as spent and removes a fresh
entry. -/
theorem leads_cacheSpendEnd (lib : MapSliceLibrary G W D)
    (cache : Linked G.p BtcdCacheRV64.image m)
    (jumps : Linked G.p BtcdJumpsRV64.image m)
    (now : Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64) depth
      (cacheSpendHolds (u 2) v) (cacheSpendHolds (u 2) v) new k m)
    (pool : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
      (cacheSpendHolds (u 2) v) ms m)
    (other : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
      (cacheSpendHolds (u 2) v) ks m)
    (apart : ∀ s ∈ ms, Away s ks) (deep : D ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551392#64, 224))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (total : Owned G.p.readable G.p.writable 8 (v + 88#64, 8))
    (away : Away (u 2 + 18446744073709551392#64, 224) [(u 2 + 8#64, 24), (v + 88#64, 8)])
    (db : Shown G.p.readable 8 (v, 8)) (shown : Shown G.p.readable 8 (u 11, 36))
    (own : Within S.I (u 11, 36)) (key : keyAt S.start (u 11) 36 = spendKey o)
    (mem : (a, 40) ∈ es) (entries : ∀ s ∈ es, s ∈ ks)
    (entry : CoinEntryAt G S' m a e)
    (coins : CoinsAt G S' W m (v + 24#64) ms es f t n)
    (at_ : t.entry o = some e) (map : f (spendKey o) = some a) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread) (top : r 2 = u 2 + 18446744073709551392#64)
    (thread : r 27 = G.thread) (at5 : r 5 = a)
    (back : readLE m (u 2 + 18446744073709551392#64) 8 = u 1)
    (self : readLE m (u 2 + 8#64) 8 = v) (input : readLE m (u 2 + 16#64) 8 = u 11)
    (slot : readLE m (u 2 + 18446744073709551592#64) 8 = a)
    (finish : ∀ q last ms' f', q 10 = 0#64 → q 11 = 0#64 → Still S.I S.start last →
      (∀ s ∈ ks, Apart s (a, 40) → Same s m last) → (∀ s ∈ ms', Away s ks) →
      (∀ s ∈ ms', Fresh G start last ms s) →
      Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551392#64)
        (cacheSpendHolds (u 2) v) (ms' ++ ks) last →
      CoinsAt G S' W last (v + 24#64) ms' es f' (t.consume o) n →
      claim q last) :
    Leads G.p G.lib ⟨0x2f07c2#64, r, m⟩
      (Returned G ⟨btcdRV64CacheSpendBase, u, start⟩ ws cost claim) := by
  have still := now.world.still
  have skirts := now.skirts
  have cells := entry.cells
  have clear := other.away _ (entries _ mem)
  have flags := entry.flags
  have entries' := fun s (h : s ∈ es) => entries s h
  by_cases old : e.spent = true
  case pos =>
    have spent : e.spend = e := by simp only [CoinEntry.spend, old, ↓reduceIte]
    have two : BitVec.ofNat 64 (flagByte e) &&& 2#64 ≠ 0#64 := fun h =>
      absurd ((flag_spent e).mp h) (by simp [old])
    go_run
    rw [ite_eq_right two]
    have same : ∀ s ∈ es, Same s m m := fun _ _ _ _ => rfl
    have marked := coins.replace lib.toCoinMapRules map (heap := m) entry
      (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
    refine leads_cacheSpendFresh (t := Function.update t o (some (some e))) lib cache jumps now pool
      other apart deep frame args total away db shown own key (entries _ mem) entries entry marked
      link thread' ?top ?thread ?at5 back self input slot
      fun q last ms' f' zero one still' same' away' new' pool' coins' => ?_
    case top => simp only [↓readPut]
    case thread => simp only [↓readPut]
    case at5 => simp only [↓readPut]
    refine finish q last ms' f' zero one still' (fun s mem _ => same' s mem) away' new' pool' ?_
    have eq : t.consume o = if e.fresh = true then Function.update t o none
        else Function.update t o (some (some e)) := by
      simp only [CoinTable.consume, at_, CoinTable.spend, Option.map_some, spent]
    rw [eq]
    split
    case isTrue fresh =>
      rw [ite_eq_left fresh, Function.update_idem] at coins'
      exact coins'
    case isFalse fresh =>
      rw [ite_eq_right fresh] at coins'
      exact coins'
  case neg =>
    have two : BitVec.ofNat 64 (flagByte e) &&& 2#64 = 0#64 :=
      (flag_spent e).mpr (by simpa using old)
    have spent : e.spend = { e with spent := true, modified := true } := by
      simp only [CoinEntry.spend, old, Bool.false_eq_true, ↓reduceIte]
    go_run
    rw [ite_eq_left two]
    go_run 0x1d0
    generalize memory : Btcd.RiscV.storeLE 1 m (a + 36#64)
      (BitVec.ofNat 64 (flagByte e) ||| 6#64) = mid at *
    have stores : Changes [(a, 40)] m mid := by
      rw [← memory]
      region
    have off (s : Word × Nat) (h : Apart s (a, 40)) : Same s m mid :=
      same_off stores (away_cons h away_nil)
    have entry' : CoinEntryAt G S' mid a e.spend := by
      rw [spent]
      exact
        { some := entry.some
          cells := cells
          amount := by
            rw [← memory]
            simp only [readMemory]
            exact entry.amount
          script := by
            rw [← memory]
            simp only [readMemory]
            exact entry.script
          len := by
            rw [← memory]
            simp only [readMemory]
            exact entry.len
          room := by
            rw [← memory]
            simp only [readMemory]
            exact entry.room
          height := by
            rw [← memory]
            simp only [readMemory]
            exact entry.height
          low := entry.low
          flags := by
            rw [← memory]
            simp only [readMemory]
            exact flag_marked e (by simpa using old) }
    have inside : ∀ s ∈ [(a, 40)], s ∈ ms ++ ks := fun s h => by
      obtain rfl := List.mem_singleton.mp h
      exact List.mem_append_right _ (entries _ mem)
    obtain ⟨now', pools⟩ := now.commit (pool.join other)
      (stores.mono fun s h => List.mem_append_right _ (inside s h))
    have marked := coins.replace lib.toCoinMapRules map entry'
      (fun s h => off s (apart s h _ (entries _ mem)))
      fun s h => off s (coins.beside mem s h).symm
    have frame' : Same (u 2 + 18446744073709551392#64, 224) m mid :=
      off _ (clear _ (.head _)).symm
    have args' : Same (u 2 + 8#64, 24) m mid := off _ (clear _ (.tail _ (.head _))).symm
    refine leads_cacheSpendFresh (t := Function.update t o (some (some e.spend))) lib cache jumps
      now'
      pools.split.1 pools.split.2 apart deep frame args total away db shown own key
      (entries _ mem) entries entry' marked link
      thread' ?top ?thread ?at5 ((frame'.read (by region)).trans back)
      ((args'.read (by region)).trans self) ((args'.read (by region)).trans input)
      ((frame'.read (by region)).trans slot)
      fun q last ms' f' zero one still' same' away' new' pool' coins' => ?_
    case top => simp only [↓readPut]
    case thread => simp only [↓readPut]
    case at5 => simp only [↓readPut]
    refine finish q last ms' f' zero one still' (fun s h far => same_trans (off s far) (same' s h))
      away' new' pool' ?_
    have eq : t.consume o = if e.spend.fresh = true then Function.update t o none
        else Function.update t o (some (some e.spend)) := by
      have fresh : e.spend.fresh = e.fresh := by rw [spent]
      simp only [CoinTable.consume, at_, CoinTable.spend, Option.map_some, fresh]
    rw [eq]
    split
    case isTrue fresh =>
      rw [ite_eq_left fresh, Function.update_idem] at coins'
      exact coins'
    case isFalse fresh =>
      rw [ite_eq_right fresh] at coins'
      exact coins'

end BtcLean.Impl.ISA.RV64.Chain
