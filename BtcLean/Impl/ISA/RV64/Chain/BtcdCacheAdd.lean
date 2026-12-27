import BtcLean.Impl.ISA.BlockImages.BtcdCacheRV64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinAdd
import BtcLean.Impl.ISA.RV64.Chain.CoinCode
import BtcLean.Impl.ISA.RV64.Chain.Go.MapSlice

/-!
  # Adding one output to btcd's coin cache on RV64

  Checked claims:
  * `leads_cacheAdd`: `(*utxoCache).addTxOut` adds the output to the cache or leaves it out.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n height D : Nat}
  {ms es : List (Word × Nat)} {o : OutPoint} {out : TxOut} {base : Bool}

/-- What a call of the cache's `addTxOut` takes from the heap. -/
abbrev cacheAddCost (G : Program) (W : CoinMapView) (out : TxOut) (n : Nat) : Nat :=
  4 * G.fee + 2 * out.scriptPubKey.code.val.length + W.total n

/-- A height that the program has stored in four bytes and loaded again. -/
private theorem height_twice {h : Nat} (low : h < 2 ^ 31) : BitVec.setWidth 64
    (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 h)) >>> 0)) =
      BitVec.ofNat 64 h := by
  have (x : Word) : BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.signExtend 64 (BitVec.setWidth 32 x) >>> 0)) =
        BitVec.setWidth 64 (BitVec.setWidth 32 x) := by bv_decide
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

/-- The ranges that `addTxOut` holds, apart from the map and the entries: the new script, the
new entry, the frame, the arguments and the count of the memory. -/
private abbrev cacheAddHolds (x v a z : Word) (len : Nat) : List (Word × Nat) :=
  [(z, len), (a, 40), (x + 18446744073709551528#64, 88), (x + 8#64, 64), (v + 88#64, 8)]

set_option maxRecDepth 65536 in
/-- The new entry at `a` is complete. The function puts it into the map and counts its
memory. -/
private theorem leads_cacheInsert {u q : Nat → Word} {start heap : Memory} {a z : Word} {k : Nat}
    {e : CoinEntry} (lib : MapSliceLibrary G W D) (cache : Linked G.p BtcdCacheRV64.image heap)
    (now : Now G S
      ⟨u 2, [(u 2 + 8#64, 64), (u 10 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, start⟩
      (u 2 + 18446744073709551528#64) (D + 8)
      (cacheAddHolds (u 2) (u 10) a z out.scriptPubKey.code.val.length)
      (cacheAddHolds (u 2) (u 10) a z out.scriptPubKey.code.val.length)
      [(z, out.scriptPubKey.code.val.length), (a, 40)] k heap)
    (pool : Pool G S
      ⟨u 2, [(u 2 + 8#64, 64), (u 10 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, start⟩
      (u 2 + 18446744073709551528#64)
      (cacheAddHolds (u 2) (u 10) a z out.scriptPubKey.code.val.length) (ms ++ es) heap)
    (enough : W.total n ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551528#64, 88))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 64))
    (total : Owned G.p.readable G.p.writable 8 (u 10 + 88#64, 8))
    (away : Away (u 2 + 18446744073709551528#64, 88) [(u 2 + 8#64, 64), (u 10 + 88#64, 8)])
    (near : Away (a, 40) [(u 2 + 18446744073709551528#64, 88), (u 2 + 8#64, 64),
      (u 10 + 88#64, 8)])
    (side : Away (z, out.scriptPubKey.code.val.length) [(a, 40),
      (u 2 + 18446744073709551528#64, 88), (u 2 + 8#64, 64), (u 10 + 88#64, 8)])
    (back : readLE heap (u 2 + 18446744073709551528#64) 8 = u 1) (link : (u 1).toNat % 2 = 0)
    (thread : u 27 = G.thread) (self : readLE heap (u 2 + 48#64) 8 = u 10)
    (slot : readLE heap (u 2 + 18446744073709551608#64) 8 = a)
    (here : CoinEntryAt G (S.keep heap [(z, out.scriptPubKey.code.val.length)]) heap a e)
    (cap : readLE heap (a + 24#64) 8 = BitVec.ofNat 64 out.scriptPubKey.code.val.length)
    (coins : CoinsAt G S W heap (u 10 + 24#64) ms es f t n)
    (key : keyAt heap (u 2 + 8#64) 36 = spendKey o)
    (new : ∀ s ∈ [(a, 40)], Fresh G start heap es s)
    (fresh : ∀ s ∈ [(z, out.scriptPubKey.code.val.length)], Fresh G start heap [] s)
    (top : q 2 = u 2 + 18446744073709551528#64) (thread' : q 27 = G.thread) (at11 : q 11 = a) :
    Leads G.p G.lib ⟨0x2f03b4#64, q, heap⟩
      (Returned G ⟨btcdRV64CacheAddBase, u, start⟩
        ([(u 2 + 8#64, 64), (u 10 + 88#64, 8)] ++ (ms ++ es)) (cacheAddCost G W out n)
        fun q heap => q 10 = 0#64 ∧ q 11 = 0#64 ∧ ∃ ms' es' f' vs,
          CoinsAt G (S.keep heap vs) W heap (u 10 + 24#64) ms' es' f'
            (Function.update t o (Option.some (Option.some e))) (n + 1) ∧
          (∀ s ∈ ms', Fresh G start heap ms s) ∧ (∀ s ∈ es', Fresh G start heap es s) ∧
          (∀ s ∈ vs, Fresh G start heap [] s) ∧ ∀ s ∈ vs, Away s (ms' ++ es')) := by
  have still := now.world.still
  have skirts := now.skirts
  have before : Still S.I S.start heap := still
  delta cacheAddHolds at *
  go_run
  have ⟨maps, entries⟩ := pool.split
  refine leads_slicePut (b := spendKey o) lib now maps entries coins.far (f := f) (n := n) ?holds
    ?stores ?link ?top ?thread ?deep ?sub ?use ?inner ?cheap ?key ?linked ?rest
  case holds =>
    refine lib.same coins.map (maps.same
      (w := [(u 2 + 18446744073709551528#64, 88)]) ?_ ?_)
    · go_side
    · go_side
  case linked => assumption
  case key =>
    refine .trans (keyAt_copy (copy_halves (n := 9) fun k lt => ?_)) key
    interval_cases k <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, readMemory] <;>
      exact half_copied _ _
  case rest =>
    go_next q' heap' ⟨others, same', ms', ⟨maps', away', new'⟩, holds'⟩
    have some_ := here.some
    have cells := here.cells
    go_run
    rw [ite_eq_right some_]
    go_run
    go_return
    have store : Changes [(u 10 + 88#64, 8)] heap'
        (Btcd.RiscV.storeLE 8 heap' (u 10 + 88#64)
          (BitVec.ofNat 64 out.scriptPubKey.code.val.length +
            (40#64 + readLE heap (u 10 + 88#64) 8))) := by region
    generalize Btcd.RiscV.storeLE 8 heap' (u 10 + 88#64)
      (BitVec.ofNat 64 out.scriptPubKey.code.val.length +
        (40#64 + readLE heap (u 10 + 88#64) 8)) = last at *
    obtain ⟨after, both⟩ := now.commit (maps'.join others) (store.mono (by simp))
    have ⟨maps'', others'⟩ := both.split
    have off_a : Away (a, 40) [(u 10 + 88#64, 8)] := fun t mem =>
      near t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
    have off_z : Away (z, out.scriptPubKey.code.val.length) [(u 10 + 88#64, 8)] := fun t mem =>
      side t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
    have kept (s : Word × Nat) (mem : s ∈ cacheAddHolds (u 2) (u 10) a z
        out.scriptPubKey.code.val.length) (one : Away s [(u 2 + 18446744073709551528#64, 88)])
        (two : Away s [(u 10 + 88#64, 8)]) : Same s heap last := fun x hit => by
      refine (same_off store two x hit).trans ?_
      refine (spares s mem x hit (outside_iff.mpr ?_)).trans ?_
      · intro q write other
        obtain rfl := List.mem_singleton.mp write
        exact one _ (.head _) x hit ((show Part (u 2 + 18446744073709551536#64, 64)
          (u 2 + 18446744073709551528#64, 88) by region) x other)
      · exact same_off (w := [(u 2 + 18446744073709551528#64, 88)]) (by region) one x hit
    have keep_a : Same (a, 40) heap last :=
      kept _ (by simp [cacheAddHolds]) (fun t mem => near t (by
        rw [List.mem_singleton.mp mem]; exact .head _)) off_a
    have keep_z : Same (z, out.scriptPubKey.code.val.length) heap last :=
      kept _ (by simp [cacheAddHolds]) (fun t mem => side t (by
        rw [List.mem_singleton.mp mem]; exact .tail _ (.head _))) off_z
    have old : CoinsAt G (S.keep last [(z, out.scriptPubKey.code.val.length)]) W heap
        (u 10 + 24#64) ms es f t n :=
      (extends_keep after.world.still).coins coins
    have entry : CoinEntryAt G (S.keep last [(z, out.scriptPubKey.code.val.length)]) last a e :=
      ((extends_more before after.world.still (fun s mem => ⟨s, mem, .refl⟩)
        fun s mem => List.mem_singleton.mp mem ▸ keep_z).coinEntry here).same keep_a
    have far_es : Away (a, 40) es := fun s mem => (others.away s mem (a, 40) (by simp)).symm
    refine ⟨trivial, trivial, ms', (a, 40) :: es, Function.update f (spendKey o) (some a),
      [(z, out.scriptPubKey.code.val.length)], ?coins, ?f1, ?f2, ?f3, ?f4⟩
    case coins =>
      refine old.add (fun s mem => same_trans (same' s mem) (same_off store fun t one => ?_))
        (lib.same holds' fun s mem => same_off store fun t one => ?_) entry far_es
        fun s mem => ?_
      · exact List.mem_singleton.mp one ▸ others.away s mem _ (by simp)
      · exact List.mem_singleton.mp one ▸ maps'.away s mem _ (by simp)
      · exact away_cons (maps'.away s mem _ (by simp)) (away' s mem)
    case f1 => exact fun s mem => (new' s mem).last (maps''.held s mem)
    case f2 =>
      refine List.forall_mem_cons.mpr ⟨(new _ (by simp)).last (after.held _ (by simp)),
        others'.fresh start⟩
    case f3 =>
      intro s mem
      obtain rfl := List.mem_singleton.mp mem
      exact (fresh _ mem).last (after.held _ (by simp))
    case f4 =>
      intro s mem
      obtain rfl := List.mem_singleton.mp mem
      intro t one
      rcases List.mem_append.mp one with one | one
      · exact (maps'.away t one _ (by simp)).symm
      rcases List.mem_cons.mp one with rfl | one
      · exact side _ (by simp)
      · exact (others.away t one _ (by simp)).symm
  all_goals first | (simp only [↓readPut]; done) | go_side

set_option maxRecDepth 65536 in
/-- The new entry at `a` has its amount and its copy of the script at `z`. The function stores
the height and the flags. -/
private theorem leads_cachePut {u q : Nat → Word} {start heap : Memory} {a z : Word} {k : Nat}
    (lib : MapSliceLibrary G W D) (cache : Linked G.p BtcdCacheRV64.image heap)
    (now : Now G S
      ⟨u 2, [(u 2 + 8#64, 64), (u 10 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, start⟩
      (u 2 + 18446744073709551528#64) (D + 8)
      (cacheAddHolds (u 2) (u 10) a z out.scriptPubKey.code.val.length)
      (cacheAddHolds (u 2) (u 10) a z out.scriptPubKey.code.val.length)
      [(z, out.scriptPubKey.code.val.length), (a, 40)] k heap)
    (pool : Pool G S
      ⟨u 2, [(u 2 + 8#64, 64), (u 10 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, start⟩
      (u 2 + 18446744073709551528#64)
      (cacheAddHolds (u 2) (u 10) a z out.scriptPubKey.code.val.length) (ms ++ es) heap)
    (enough : W.total n ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551528#64, 88))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 64))
    (total : Owned G.p.readable G.p.writable 8 (u 10 + 88#64, 8))
    (cells : Owned G.p.readable G.p.writable 8 (a, 40)) (some : a ≠ 0#64)
    (array : Owned G.p.readable G.p.writable 1 (z, out.scriptPubKey.code.val.length))
    (away : Away (u 2 + 18446744073709551528#64, 88) [(u 2 + 8#64, 64), (u 10 + 88#64, 8)])
    (near : Away (a, 40) [(u 2 + 18446744073709551528#64, 88), (u 2 + 8#64, 64),
      (u 10 + 88#64, 8)])
    (side : Away (z, out.scriptPubKey.code.val.length) [(a, 40),
      (u 2 + 18446744073709551528#64, 88), (u 2 + 8#64, 64), (u 10 + 88#64, 8)])
    (back : readLE heap (u 2 + 18446744073709551528#64) 8 = u 1) (link : (u 1).toNat % 2 = 0)
    (thread : u 27 = G.thread) (self : readLE heap (u 2 + 48#64) 8 = u 10)
    (slot : readLE heap (u 2 + 18446744073709551608#64) 8 = a)
    (first : readLE heap (u 2 + 64#64) 1 = if base then 1#64 else 0#64)
    (at_ : readLE heap (u 2 + 68#64) 4 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (amount : readLE heap a 8 = BitVec.ofNat 64 out.value.toNat)
    (script : readLE heap (a + 8#64) 8 = z)
    (len : readLE heap (a + 16#64) 8 = BitVec.ofNat 64 out.scriptPubKey.code.val.length)
    (cap : readLE heap (a + 24#64) 8 = BitVec.ofNat 64 out.scriptPubKey.code.val.length)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (copied : Symbolic.Bytes heap z out.scriptPubKey.code.val)
    (coins : CoinsAt G S W heap (u 10 + 24#64) ms es f t n)
    (key : keyAt heap (u 2 + 8#64) 36 = spendKey o)
    (new : ∀ s ∈ [(a, 40)], Fresh G start heap es s)
    (fresh : ∀ s ∈ [(z, out.scriptPubKey.code.val.length)], Fresh G start heap [] s)
    (top : q 2 = u 2 + 18446744073709551528#64) (thread' : q 27 = G.thread) (at11 : q 11 = a) :
    Leads G.p G.lib ⟨0x2f039a#64, q, heap⟩
      (Returned G ⟨btcdRV64CacheAddBase, u, start⟩
        ([(u 2 + 8#64, 64), (u 10 + 88#64, 8)] ++ (ms ++ es)) (cacheAddCost G W out n)
        fun q heap => q 10 = 0#64 ∧ q 11 = 0#64 ∧ ∃ ms' es' f' vs,
          CoinsAt G (S.keep heap vs) W heap (u 10 + 24#64) ms' es' f'
            (Function.update t o (Option.some (Option.some
              ⟨⟨out, height, base⟩, false, true, true⟩))) (n + 1) ∧
          (∀ s ∈ ms', Fresh G start heap ms s) ∧ (∀ s ∈ es', Fresh G start heap es s) ∧
          (∀ s ∈ vs, Fresh G start heap [] s) ∧ ∀ s ∈ vs, Away s (ms' ++ es')) := by
  have still := now.world.still
  have skirts := now.skirts
  delta cacheAddHolds at *
  rcases Bool.eq_false_or_eq_true base with flag | flag
  all_goals
    simp only [flag, Bool.false_eq_true, ↓reduceIte] at first
    go_run 0xdc
    generalize memory : Btcd.RiscV.storeLE 1 _ (a + 36#64) _ = last
    have stores : Changes [(a, 40)] heap last := by
      rw [← memory]
      region
    have high : readLE last (a + 32#64) 4 = BitVec.ofNat 64 height := by
      rw [← memory]
      simp only [readMemory]
      exact height_twice low
    have flags : readLE last (a + 36#64) 1 =
        BitVec.ofNat 64 (flagByte ⟨⟨out, height, base⟩, false, true, true⟩) := by
      rw [← memory, flag]
      simp only [readMemory]
      rfl
    rw [memory] at cache
    have off : ∀ s ∈ [(u 2 + 18446744073709551528#64, 88), (u 2 + 8#64, 64),
        (u 10 + 88#64, 8)], Away s [(a, 40)] := fun s mem t one => by
      obtain rfl := List.mem_singleton.mp one
      exact Apart.symm (near s mem)
    have off_z : Away (z, out.scriptPubKey.code.val.length) [(a, 40)] := fun t one => by
      obtain rfl := List.mem_singleton.mp one
      exact side _ List.mem_cons_self
    have still_frame : Same (u 2 + 18446744073709551528#64, 88) heap last :=
      same_off stores (off _ (.head _))
    have still_args : Same (u 2 + 8#64, 64) heap last :=
      same_off stores (off _ (.tail _ (.head _)))
    obtain ⟨now', pool'⟩ := now.commit pool (stores.mono (by simp))
    have entry : CoinEntryAt G (S.keep last [(z, out.scriptPubKey.code.val.length)]) last a
        ⟨⟨out, height, base⟩, false, true, true⟩ :=
      { some := some
        cells := cells
        amount := by
          rw [← memory]
          simp only [readMemory]
        script := by
          have at_z : readLE last (a + 8#64) 8 = z := by
            rw [← memory]
            simp only [readMemory]
          rw [at_z]
          exact ⟨array.toShown, keep_within (.head _),
            copied.same rfl (same_off stores off_z)⟩
        len := by
          rw [← memory]
          simp only [readMemory]
        room := ⟨out.scriptPubKey.code.val.length, by
          rw [← memory]
          simp only [readMemory], le_rfl, by show out.scriptPubKey.code.val.length < 2 ^ 63; omega⟩
        height := high
        low := low
        flags := flags }
    have ms_same : ∀ s ∈ ms, Same s heap last := fun s mem => same_off stores fun t one =>
      by
        obtain rfl := List.mem_singleton.mp one
        exact pool.away s (List.mem_append_left _ mem) _ (.tail _ (.head _))
    have es_same : ∀ s ∈ es, Same s heap last := fun s mem => same_off stores fun t one =>
      by
        obtain rfl := List.mem_singleton.mp one
        exact pool.away s (List.mem_append_right _ mem) _ (.tail _ (.head _))
    refine leads_cacheInsert (e := ⟨⟨out, height, base⟩, false, true, true⟩) lib cache now' pool'
      enough frame args total away near side ?back link thread ?self ?slot entry ?cap
      (coins.same lib.toCoinMapRules ms_same es_same) ?key
      (fun s mem => (new s mem).last (now'.held s (by
        obtain rfl := List.mem_singleton.mp mem
        exact .tail _ (.head _))))
      (fun s mem => (fresh s mem).last (now'.held s (by
        obtain rfl := List.mem_singleton.mp mem
        exact .head _)))
      ?top ?thread ?at11
    case back => exact (still_frame.read (by region)).trans back
    case self => exact (still_args.read (by region)).trans self
    case slot => exact (still_frame.read (by region)).trans slot
    case cap =>
      rw [← memory]
      simp only [readMemory]
    case key => exact (key_same (by region)).trans key
    all_goals simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- The cache is at X10 and the output at X11. X12 says whether the transaction is a coinbase,
and X13 has the height. The outpoint is on the stack. The new entry has its own copy of the
script, which is an input from then on. -/
theorem leads_cacheAdd (rt : Runtime G) (tokens : TokenLibrary G) (table : OpcodeRecords G S)
    (lib : MapSliceLibrary G W D) (room : G.deep + 368 ≤ D)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (byte : Constant S btcdRV64ByteTypeBase btcdRV64ByteType)
    (code : CoinCode G.p m) (cache : Linked G.p BtcdCacheRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 64), (r 10 + 88#64, 8)] (ms ++ es) (D + 96)
      (cacheAddCost G W out n))
    (able : ∀ s ∈ ms ++ es, Able G S s)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 64))
    (total : Owned G.p.readable G.p.writable 8 (r 10 + 88#64, 8))
    (coins : CoinsAt G S W m (r 10 + 24#64) ms es f t n) (output : OutputAt G S (r 11) out)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (first : r 12 &&& 255#64 = if base then 1#64 else 0#64)
    (at_ : r 13 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (key : keyAt m (r 2 + 8#64) 36 = spendKey o) :
    Leads G.p G.lib ⟨btcdRV64CacheAddBase, r, m⟩
      (Returned G ⟨btcdRV64CacheAddBase, r, m⟩
        ([(r 2 + 8#64, 64), (r 10 + 88#64, 8)] ++ (ms ++ es)) (cacheAddCost G W out n)
        fun q heap => q 10 = 0#64 ∧ q 11 = 0#64 ∧ ∃ ms' es' f' vs,
          CoinsAt G (S.keep heap vs) W heap (r 10 + 24#64) ms' es' f'
            (t.put o ⟨out, height, base⟩) (n + 1) ∧
          (∀ s ∈ ms', Fresh G m heap ms s) ∧ (∀ s ∈ es', Fresh G m heap es s) ∧
          (∀ s ∈ vs, Fresh G m heap [] s) ∧ ∀ s ∈ vs, Away s (ms' ++ es')) := by
  have pool := ready.pool (l := []) (hs := ms ++ es) able (fun _ _ _ mem => nomatch mem)
    (n := 88) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es)
  clear ready able
  have enough : cacheAddCost G W out n =
      4 * G.fee + 2 * out.scriptPubKey.code.val.length + W.total n := rfl
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 88
  replace now := now.widen (hs := ms ++ es)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  obtain ⟨shown, own, value, slice, text⟩ := output
  obtain ⟨cap, space, roomy, big⟩ := slice.room
  have len := slice.len
  simp only [BitVec.add_assoc, addLiterals] at len space
  go_run
  go_keep pool leads_unspendable rt tokens table jumps sigs with q heap judged
  replace coins := coins.same lib.toCoinMapRules (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 2 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes
  unfold CoinTable.put
  dsimp only
  by_cases away_ : leftOut out.scriptPubKey.code.val
  · rw [ite_eq_left away_] at judged ⊢
    go_run
    go_return
    refine ⟨trivial, trivial, ms, es, f, [], ?c, ?one, ?two, ?three, ?four⟩
    case c =>
      exact (extends_keep now.world.still).coins (coins.grow lib.toCoinMapRules (Nat.le_succ n))
    case one => exact pool.split.1.fresh m
    case two => exact pool.split.2.fresh m
    case three => exact fun _ mem => nomatch mem
    case four => exact fun _ mem => nomatch mem
  rw [ite_eq_right away_] at judged ⊢
  have size : readLE S.start 0x531ec0#64 8 = 40#64 := type.read 0 8 40 (by decide)
  have own_ : Within S.I (0x531ec0#64, 48) := type.own
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.newObject S _ _ 40 8 with y heap ⟨made, cells, zeros⟩
  have near : Away (y 10, 40) [(r 2 + 18446744073709551528#64, 88), (r 2 + 8#64, 64),
      (r 10 + 88#64, 8)] := by with_reducible assumption
  replace pool := pool.cons_stores was able (by region) made
  replace coins := coins.same lib.toCoinMapRules (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 2 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes was able
  have kind : Within S.I (0x4a1a40#64, 48) := byte.own
  have width : readLE S.start 0x4a1a40#64 8 = 1#64 := byte.read 0 8 1 (by decide)
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.makeSlice S _ _ 1 out.scriptPubKey.code.val.length
    out.scriptPubKey.code.val.length 1 with z heap ⟨made', cells', -⟩
  have side : Away (z 10, 1 * out.scriptPubKey.code.val.length) [(y 10, 40),
      (r 2 + 18446744073709551528#64, 88), (r 2 + 8#64, 64), (r 10 + 88#64, 8)] := by
    with_reducible assumption
  replace pool := pool.cons_stores was able (by region) made'
  replace coins := coins.same lib.toCoinMapRules (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 2 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes was able
  rw [Nat.one_mul] at now pool made' cells' side
  have barrier := rt.flag
  go_run
  go_meet_keep pool 0x2f037a [5 ↦ BitVec.ofNat 64 out.scriptPubKey.code.val.length, 10 ↦ z 10,
    11 ↦ y 10] with v heap
  go_run
  rw [ite_eq_right (lt_irrefl _)]
  go_run
  replace coins := coins.same lib.toCoinMapRules (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 2 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes
  have stores : Changes [(y 10, 40)] heap (Btcd.RiscV.storeLE 8 heap (y 10 + 8#64) (z 10)) := by
    region
  have joined := now.commit pool (stores.mono (by simp))
  have holds : ∀ s ∈ [(y 10, 40), (r 2 + 18446744073709551528#64, 88), (r 2 + 8#64, 64),
      (r 10 + 88#64, 8)], s ∈ cacheAddHolds (r 2) (r 10) (y 10) (z 10)
        out.scriptPubKey.code.val.length := fun s mem => List.mem_cons_of_mem _ mem
  have done : ∀ (q' : Nat → Word) (last : Memory),
      Now G S
        ⟨r 2, [(r 2 + 8#64, 64), (r 10 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, m⟩
        (r 2 + 18446744073709551528#64) (D + 8)
        (cacheAddHolds (r 2) (r 10) (y 10) (z 10) out.scriptPubKey.code.val.length)
        (cacheAddHolds (r 2) (r 10) (y 10) (z 10) out.scriptPubKey.code.val.length)
        [(z 10, out.scriptPubKey.code.val.length), (y 10, 40)] (W.total n) last →
      Pool G S
        ⟨r 2, [(r 2 + 8#64, 64), (r 10 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, m⟩
        (r 2 + 18446744073709551528#64)
        (cacheAddHolds (r 2) (r 10) (y 10) (z 10) out.scriptPubKey.code.val.length)
        (ms ++ es) last →
      Linked G.p BtcdCacheRV64.image last →
      (∀ s ∈ [(y 10, 40), (r 2 + 18446744073709551528#64, 88), (r 2 + 8#64, 64),
        (r 10 + 88#64, 8)], Same s (Btcd.RiscV.storeLE 8 heap (y 10 + 8#64) (z 10)) last) →
      (∀ s ∈ ms ++ es, Same s heap last) →
      Symbolic.Bytes last (z 10) out.scriptPubKey.code.val → q' 2 = r 2 + 18446744073709551528#64 →
      q' 27 = G.thread → q' 11 = y 10 →
      Leads G.p G.lib ⟨0x2f039a#64, q', last⟩
        (Returned G ⟨btcdRV64CacheAddBase, r, m⟩
          ([(r 2 + 8#64, 64), (r 10 + 88#64, 8)] ++ (ms ++ es)) (cacheAddCost G W out n)
          fun q heap => q 10 = 0#64 ∧ q 11 = 0#64 ∧ ∃ ms' es' f' vs,
            CoinsAt G (S.keep heap vs) W heap (r 10 + 24#64) ms' es' f'
              (Function.update t o (Option.some (Option.some
              ⟨⟨out, height, base⟩, false, true, true⟩))) (n + 1) ∧
            (∀ s ∈ ms', Fresh G m heap ms s) ∧ (∀ s ∈ es', Fresh G m heap es s) ∧
            (∀ s ∈ vs, Fresh G m heap [] s) ∧ ∀ s ∈ vs, Away s (ms' ++ es')) := by
    intro q' last now' pool' cache' kept pbytes copied top thread' at11
    refine leads_cachePut (f := f) (a := y 10) (z := z 10) lib cache' now' pool' le_rfl frame args
      total cells
      ?nonzero cells' away near side ?back link thread ?self ?slot ?first ?atHeight low ?amount
      ?pointer ?lenCell ?capCell small copied ?heldCoins ?spotKey ?newCell ?newArray top
      thread' at11
    case nonzero => exact Fresh.ne_zero made (by omega)
    all_goals
      have cell := kept (y 10, 40) (.head _)
      have slots := kept (r 2 + 18446744073709551528#64, 88) (.tail _ (.head _))
      have passed := kept (r 2 + 8#64, 64) (.tail _ (.tail _ (.head _)))
    case back => exact (slots.read (by region)).trans (by simp only [readMemory])
    case self => exact (passed.read (by region)).trans (by simp only [readMemory])
    case slot => exact (slots.read (by region)).trans (by simp only [readMemory])
    case first =>
      refine (passed.read (by region)).trans ?_
      simp only [readMemory]
      exact (flag_stored _).trans first
    case atHeight =>
      refine (passed.read (by region)).trans ?_
      simp only [readMemory]
      exact height_stored low
    case amount => exact (cell.read (by region)).trans (by simp only [readMemory])
    case pointer => exact (cell.read (by region)).trans (by simp only [readMemory])
    case lenCell => exact (cell.read (by region)).trans (by simp only [readMemory])
    case capCell => exact (cell.read (by region)).trans (by simp only [readMemory])
    case heldCoins =>
      exact coins.same lib.toCoinMapRules (fun s mem => pbytes s (List.mem_append_left _ mem))
        fun s mem => pbytes s (List.mem_append_right _ mem)
    case spotKey =>
      have part : Part (r 2 + 8#64, 36) (r 2 + 8#64, 64) := by region
      have write : Same (r 2 + 8#64, 36) heap (Btcd.RiscV.storeLE 8 heap (y 10 + 8#64) (z 10)) :=
        same_store same_refl (by region) _
      exact (key_same (same_trans write fun x hit => passed x (part x hit))).trans key
    case newCell =>
      intro s one
      obtain rfl := List.mem_singleton.mp one
      exact (now'.made _ (.tail _ (.head _))).more (List.nil_subset _)
    case newArray =>
      intro s one
      obtain rfl := List.mem_singleton.mp one
      exact now'.made _ (.head _)
  by_cases eq : z 10 = readLE S.start (r 11 + 8#64) 8
  · rw [ite_eq_left eq]
    have copied : Symbolic.Bytes (Btcd.RiscV.storeLE 8 heap (y 10 + 8#64) (z 10)) (z 10)
        out.scriptPubKey.code.val := by
      have source : Symbolic.Bytes (Btcd.RiscV.storeLE 8 heap (y 10 + 8#64) (z 10))
          (readLE S.start (r 11 + 8#64) 8) out.scriptPubKey.code.val :=
        text.bytes joined.1.world.still
      rwa [← eq] at source
    refine done _ _ (joined.1.less (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩)
        (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega)) joined.2 (by with_reducible assumption)
      (fun _ _ _ _ => rfl) (fun s mem => same_off stores fun t one => ?_) copied
      (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut])
    obtain rfl := List.mem_singleton.mp one
    exact pool.away s mem _ (.tail _ (.head _))
  · rw [ite_eq_right eq]
    go_run
    have still₁ := joined.1.world.still
    have source : Away (z 10, out.scriptPubKey.code.val.length)
        [(readLE S.start (r 11 + 8#64) 8, out.scriptPubKey.code.val.length)] :=
      fun s mem x hit other =>
      (now.able _ (.head _) x hit).2.2 (text.own x (List.mem_singleton.mp mem ▸ other))
    have now₁ := now.input text.own
    have pool₁ := pool.input text.own
    go_keep pool₁ rt.memmove S _ _ out.scriptPubKey.code.val.length with v' last copy
    case a => exact text.shown
    have copied : Symbolic.Bytes last (z 10) out.scriptPubKey.code.val :=
      Symbolic.Bytes.copy (text.bytes still₁) le_rfl copy
    go_run 0xc2
    have less := now.less (w' := cacheAddHolds (r 2) (r 10) (y 10) (z 10)
        out.scriptPubKey.code.val.length)
      (l' := cacheAddHolds (r 2) (r 10) (y 10) (z 10) out.scriptPubKey.code.val.length)
      (n' := [(z 10, out.scriptPubKey.code.val.length), (y 10, 40)]) (d := D + 8) (k' := W.total n)
      (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, .tail _ mem, .refl⟩)
      (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega)
    have kept (s : Word × Nat) (mem : s ∈ cacheAddHolds (r 2) (r 10) (y 10) (z 10)
        out.scriptPubKey.code.val.length)
        (far : Away s [(z 10, out.scriptPubKey.code.val.length)]) :
        Same s (Btcd.RiscV.storeLE 8 heap (y 10 + 8#64) (z 10)) last := fun x hit =>
      spares s (.tail _ mem) x hit (outside_iff.mpr fun q one other => far q one x hit other)
    refine done _ _ less (pool₁.less fun s mem => ⟨s, .tail _ mem, .refl⟩)
      (by with_reducible assumption)
      (fun s mem => kept s (holds s mem) fun t one => ?_) bytes copied
      (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut])
    obtain rfl := List.mem_singleton.mp one
    exact Apart.symm (side s mem)

end BtcLean.Impl.ISA.RV64.Chain
