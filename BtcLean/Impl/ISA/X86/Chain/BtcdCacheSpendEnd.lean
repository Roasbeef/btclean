import BtcLean.Impl.ISA.BlockRules.CoinCache
import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheSpendEnd
import BtcLean.Impl.ISA.X86.Chain.BtcdCacheSpentPush
import BtcLean.Impl.ISA.X86.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.X86.Chain.Go.MapSlice
import BtcLean.Impl.ISA.X86.Chain.Go.OutPointCopy

/-!
  # The end of a spend in btcd's coin cache on x86-64

  `addTxIn` marks the entry as spent. It removes a fresh entry from the cache, because the
  database does not have the coin.

  Checked claims:
  * `leads_cacheSpendEnd`: the end of `addTxIn` consumes the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinEntryAt CoinMapView CoinsAt Fresh Given Now Pool flagByte keyAt
  key_same same_off same_trans spendKey)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S S' : Given} {W : CoinMapView} {r u : Nat → Word} {m start : Memory}
  {t : CoinTable} {n D R depth k cost : Nat} {a v p : Word}
  {ms es ks rs ws new : List (Word × Nat)}
  {f : List (BitVec 8) → Option Word} {o : OutPoint} {e : CoinEntry}
  {claim : (Nat → Word) → Memory → Prop} {g g₀ : Flags} {fs : Word}

/-- The test for the bit for fresh coins. -/
private theorem flag_fresh (e : CoinEntry) :
    (BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e)) &&& 8#8 = 0#8) ↔ e.fresh = false := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

set_option maxRecDepth 65536 in
/-- The entry at `a` has the flags of `e`, which is already spent. -/
private theorem leads_cacheSpendFresh (lib : MapSliceLibrary G W D)
    (cache : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S u start [(u 4 + 8#64, 24), (v + 88#64, 8)] rs R cost) (big : 224 ≤ R)
    (mid : Midway G 216 u start r m)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64) depth
      (cacheSpendWrites (u 4) v) (cacheSpendHolds (u 4) v) new k m)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
      (cacheSpendHolds (u 4) v) ms m)
    (other : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
      (cacheSpendHolds (u 4) v) ks m)
    (apart : ∀ s ∈ ms, Away s ks) (deep : D ≤ depth)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (v + 88#64, 8))
    (db : Shown (reads G.p) 8 (v, 8)) (shown : Shown (reads G.p) 8 (p, 36))
    (own : Within S.I (p, 36)) (key : keyAt S.start p 36 = spendKey o)
    (mem : (a, 40) ∈ ks) (entries : ∀ s ∈ es, s ∈ ks)
    (entry : CoinEntryAt G.base S' m a e)
    (coins : CoinsAt G.base S' W m (v + 24#64) ms es f t n)
    (at2 : r 2 = a) (self : readLE m (u 4 + 8#64) 8 = v) (input : readLE m (u 4 + 16#64) 8 = p)
    (slot : readLE m (u 4 + 18446744073709551584#64) 8 = a)
    (finish : ∀ q last ms' f', q 0 = 0#64 → q 3 = 0#64 → Still S.I S.start last →
      (∀ s ∈ ks, Same s m last) → (∀ s ∈ ms', Away s ks) →
      (∀ s ∈ ms', Fresh G.base start last ms s) →
      Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
        (cacheSpendHolds (u 4) v) (ms' ++ ks) last →
      CoinsAt G.base S' W last (v + 24#64) ms' es f'
        (if e.fresh then Function.update t o none else t) n →
      claim q last) :
    Leads G.p G.lib ⟨0x7bdc6b#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheSpendBase, u, g₀, start, fs⟩ ws cost claim) := by
  delta cacheSpendWrites cacheSpendHolds at *
  have still := now.world.still
  have skirts := now.skirts
  have cells : Owned (reads G.p) (writes G.p) 8 _ := entry.cells
  have apart_a := other.away _ mem
  have flags := entry.flags
  xgo_resume 216
  have sides : Away (u 4 + 18446744073709551392#64, 224)
      [(u 4 + 8#64, 24), (v + 88#64, 8), (u 4, 8)] :=
    fun t mem => away t (List.mem_append_left rs mem)
  by_cases fresh : e.fresh = true
  case neg =>
    have zero : BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e)) &&& 8#8 = 0#8 :=
      (flag_fresh e).mpr (by simpa using fresh)
    xgo_run
    rw [ite_eq_left zero]
    xgo_run
    xgo_return
    refine finish _ _ ms f (by simp only [↓readPut]) (by simp only [↓readPut]) still
      (fun _ _ => fun _ _ => rfl) apart (pool.fresh start) (pool.join other) ?_
    rw [ite_eq_right fresh]
    exact coins
  case pos =>
    have one : BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e)) &&& 8#8 ≠ 0#8 := fun h =>
      absurd ((flag_fresh e).mp h) (by simp [fresh])
    have bytes : keyAt m p 36 = spendKey o :=
      (key_same fun x hit => still x (own x hit)).trans key
    xgo_run
    rw [ite_eq_right one]
    xgo_run
    refine leads_sliceDelete (b := spendKey o) lib now pool other apart (f := f) (n := n) ?holds
      ?stores ?link ?high ?clear ?forward ?low ?high_ ?top ?thread ?deep ?sub ?use ?inner ?key
      ?code ?spill ?slot ?rest
    case code => exact cache
    case holds =>
      simp only [↓readPut]
      refine lib.same coins.map (pool.same
        (w := [(u 4 + 18446744073709551392#64, 224)]) ?_ ?_) <;> xgo_side
    case key =>
      refine .trans ?_ bytes
      copy_outpoint
    case rest =>
      xgo_next q heap ⟨others, same', ms', ⟨maps, away', new'⟩, holds⟩
      xgo_run
      xgo_return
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
    all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The end of `addTxIn` consumes the entry: it marks a new entry as spent and removes a fresh
entry. -/
theorem leads_cacheSpendEnd (lib : MapSliceLibrary G W D)
    (cache : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S u start [(u 4 + 8#64, 24), (v + 88#64, 8)] rs R cost) (big : 224 ≤ R)
    (mid : Midway G 216 u start r m)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64) depth
      (cacheSpendWrites (u 4) v) (cacheSpendHolds (u 4) v) new k m)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
      (cacheSpendHolds (u 4) v) ms m)
    (other : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
      (cacheSpendHolds (u 4) v) ks m)
    (apart : ∀ s ∈ ms, Away s ks) (deep : D ≤ depth)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (total : Owned (reads G.p) (writes G.p) 8 (v + 88#64, 8))
    (db : Shown (reads G.p) 8 (v, 8)) (shown : Shown (reads G.p) 8 (p, 36))
    (own : Within S.I (p, 36)) (key : keyAt S.start p 36 = spendKey o)
    (mem : (a, 40) ∈ es) (entries : ∀ s ∈ es, s ∈ ks)
    (entry : CoinEntryAt G.base S' m a e)
    (coins : CoinsAt G.base S' W m (v + 24#64) ms es f t n)
    (at_ : t.entry o = some e) (map : f (spendKey o) = some a)
    (at2 : r 2 = a) (self : readLE m (u 4 + 8#64) 8 = v) (input : readLE m (u 4 + 16#64) 8 = p)
    (slot : readLE m (u 4 + 18446744073709551584#64) 8 = a)
    (finish : ∀ q last ms' f', q 0 = 0#64 → q 3 = 0#64 → Still S.I S.start last →
      (∀ s ∈ ks, Apart s (a, 40) → Same s m last) → (∀ s ∈ ms', Away s ks) →
      (∀ s ∈ ms', Fresh G.base start last ms s) →
      Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551392#64)
        (cacheSpendHolds (u 4) v) (ms' ++ ks) last →
      CoinsAt G.base S' W last (v + 24#64) ms' es f' (t.consume o) n →
      claim q last) :
    Leads G.p G.lib ⟨0x7bdc59#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheSpendBase, u, g₀, start, fs⟩ ws cost claim) := by
  have still := now.world.still
  have skirts := now.skirts
  have cells : Owned (reads G.p) (writes G.p) 8 _ := entry.cells
  have apart_a := other.away _ (entries _ mem)
  have flags := entry.flags
  have entries' := fun s (h : s ∈ es) => entries s h
  have ready' := ready
  have mid' := mid
  delta cacheSpendWrites cacheSpendHolds at *
  xgo_resume 216
  have sides : Away (u 4 + 18446744073709551392#64, 224)
      [(u 4 + 8#64, 24), (v + 88#64, 8), (u 4, 8)] :=
    fun t mem => away t (List.mem_append_left rs mem)
  by_cases old : e.spent = true
  case pos =>
    have spent : e.spend = e := by simp only [CoinEntry.spend, old, ↓reduceIte]
    have two : BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e)) &&& 2#8 ≠ 0#8 := fun h =>
      absurd ((flag_spent e).mp h) (by simp [old])
    xgo_run
    rw [ite_eq_right two]
    have same : ∀ s ∈ es, Same s m m := fun _ _ _ _ => rfl
    have marked := coins.replace lib.toCoinMapRules map (heap := m) entry
      (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
    refine leads_cacheSpendFresh (t := Function.update t o (some (some e))) lib cache ready' big
      ?mid now pool other apart deep args total db shown own key (entries _ mem) entries entry
      marked ?at2 self input slot
      fun q last ms' f' zero one still' same' away' new' pool' coins' => ?_
    case mid => xgo_midway
    case at2 => simp only [↓readPut]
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
    have two : BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e)) &&& 2#8 = 0#8 :=
      (flag_spent e).mpr (by simpa using old)
    have spent : e.spend = { e with spent := true, modified := true } := by
      simp only [CoinEntry.spend, old, Bool.false_eq_true, ↓reduceIte]
    xgo_run
    rw [ite_eq_left two]
    xgo_run 491
    generalize memory : Btcd.RiscV.storeLE 1 m (a + 36#64)
      (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e))) ||| 6#32)))) = mem' at *
    have stores : Changes [(a, 40)] m mem' := by
      rw [← memory]
      region
    have off (s : Word × Nat) (h : Apart s (a, 40)) : Same s m mem' :=
      same_off stores (away_cons h away_nil)
    have entry' : CoinEntryAt G.base S' mem' a e.spend := by
      rw [spent]
      exact
        { some := entry.some
          cells := entry.cells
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
            exact (flag_marked (by simpa using old)).trans (by rw [spent]) }
    have inside : ∀ s ∈ [(a, 40)], s ∈ ms ++ ks := fun s h => by
      obtain rfl := List.mem_singleton.mp h
      exact List.mem_append_right _ (entries _ mem)
    obtain ⟨now', pools⟩ := now.commit (pool.join other)
      (stores.mono fun s h => List.mem_append_right _ (inside s h))
    have marked := coins.replace lib.toCoinMapRules map entry'
      (fun s h => off s (apart s h _ (entries _ mem)))
      fun s h => off s (coins.beside mem s h).symm
    have args' : Same (u 4 + 8#64, 24) m mem' := off _ (apart_a _ (.tail _ (.head _))).symm
    have local' : Same (u 4 + 18446744073709551584#64, 8) m mem' :=
      off _ (Apart.symm (apart_parts (apart_a _ (.head _)) .refl (by region)))
    refine leads_cacheSpendFresh (t := Function.update t o (some (some e.spend))) lib cache ready'
      big ?mid now' pools.split.1 pools.split.2 apart deep args total db shown own key
      (entries _ mem) entries entry' marked ?at2 ((args'.read (by region)).trans self)
      ((args'.read (by region)).trans input) ((local'.read (by region)).trans slot)
      fun q last ms' f' zero one still' same' away' new' pool' coins' => ?_
    case mid => xgo_midway
    case at2 => simp only [↓readPut]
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

end BtcLean.Impl.ISA.X86.Chain
