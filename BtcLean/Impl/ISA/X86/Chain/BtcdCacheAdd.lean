import BtcLean.Impl.ISA.BlockImages.BtcdCacheAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdCacheAdd
import BtcLean.Impl.ISA.X86.Chain.BtcdCoinAdd
import BtcLean.Impl.ISA.X86.Chain.Go.MapSlice

/-!
  # Adding one output to btcd's coin cache on x86-64

  Checked claims:
  * `leads_cacheAdd`: `(*utxoCache).addTxOut` adds the output to the cache or leaves it out.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able CoinEntryAt CoinMapView CoinsAt Constant Fresh Given Now
  OutputAt Pool flagByte keep_within keyAt key_same same_off same_trans spendKey)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {W : CoinMapView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n height D : Nat}
  {ms es : List (Word × Nat)} {o : OutPoint} {out : TxOut} {base : Bool}
  {g g₀ : Flags} {fs : Word}

/-- What a call of the cache's `addTxOut` takes from the heap. -/
abbrev cacheAddCost (G : Program) (W : CoinMapView) (out : TxOut) (n : Nat) : Nat :=
  4 * G.fee + 2 * out.scriptPubKey.code.val.length + W.total n

/-- The ranges that `addTxOut` writes, apart from the map and the entries: the new script, the
new entry, the frame with the return address of a call, the arguments and the count of the
memory. -/
private abbrev cacheAddWrites (x v a z : Word) (len : Nat) : List (Word × Nat) :=
  [(z, len), (a, 40), (x + 18446744073709551520#64, 96), (x + 8#64, 64), (v + 88#64, 8)]

/-- The ranges that it holds: also the return address. -/
private abbrev cacheAddHolds (x v a z : Word) (len : Nat) : List (Word × Nat) :=
  [(z, len), (a, 40), (x + 18446744073709551520#64, 96), (x + 8#64, 64), (v + 88#64, 8),
    (x, 8)]

set_option maxRecDepth 65536 in
/-- The new entry at `a` is complete. The function puts it into the map and counts its
memory. -/
private theorem leads_cacheInsert {u q : Nat → Word} {start heap : Memory} {a z : Word} {k : Nat}
    {e : CoinEntry} (lib : MapSliceLibrary G W D) (cache : Linked G.p BtcdCacheAMD64.image heap)
    (ready : Ready G S u start [(u 4 + 8#64, 64), (u 0 + 88#64, 8)] [] (D + 96)
      (cacheAddCost G W out n))
    (mid : Midway G 88 u start q heap)
    (now : Now G.base S
      ⟨u 4, [(u 4 + 8#64, 64), (u 0 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, start⟩
      (u 4 + 18446744073709551520#64) D
      (cacheAddWrites (u 4) (u 0) a z out.scriptPubKey.code.val.length)
      (cacheAddHolds (u 4) (u 0) a z out.scriptPubKey.code.val.length)
      [(z, out.scriptPubKey.code.val.length), (a, 40)] k heap)
    (pool : Pool G.base S
      ⟨u 4, [(u 4 + 8#64, 64), (u 0 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, start⟩
      (u 4 + 18446744073709551520#64)
      (cacheAddHolds (u 4) (u 0) a z out.scriptPubKey.code.val.length) (ms ++ es) heap)
    (enough : W.total n ≤ k)
    (frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551520#64, 96))
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 64))
    (total : Owned (reads G.p) (writes G.p) 8 (u 0 + 88#64, 8))
    (sides : Away (u 4 + 18446744073709551520#64, 96) [(u 4 + 8#64, 64), (u 0 + 88#64, 8)])
    (near : Away (a, 40) [(u 4 + 18446744073709551520#64, 96), (u 4 + 8#64, 64),
      (u 0 + 88#64, 8), (u 4, 8)])
    (side : Away (z, out.scriptPubKey.code.val.length) [(a, 40),
      (u 4 + 18446744073709551520#64, 96), (u 4 + 8#64, 64), (u 0 + 88#64, 8), (u 4, 8)])
    (self : readLE heap (u 4 + 48#64) 8 = u 0)
    (slot : readLE heap (u 4 + 18446744073709551600#64) 8 = a)
    (some_ : a ≠ 0#64) (cells : Owned (reads G.p) (writes G.p) 8 (a, 40))
    (here : CoinEntryAt G.base (S.keep heap [(z, out.scriptPubKey.code.val.length)]) heap a e)
    (cap : readLE heap (a + 24#64) 8 = BitVec.ofNat 64 out.scriptPubKey.code.val.length)
    (coins : CoinsAt G.base S W heap (u 0 + 24#64) ms es f t n)
    (key : keyAt heap (u 4 + 8#64) 36 = spendKey o)
    (new : ∀ s ∈ [(a, 40)], Fresh G.base start heap es s)
    (fresh : ∀ s ∈ [(z, out.scriptPubKey.code.val.length)], Fresh G.base start heap [] s)
    (at3 : q 3 = a) :
    Leads G.p G.lib ⟨0x7bd81d#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CacheAddBase, u, g₀, start, fs⟩
        ([(u 4 + 8#64, 64), (u 0 + 88#64, 8)] ++ (ms ++ es)) (cacheAddCost G W out n)
        fun q heap => q 0 = 0#64 ∧ q 3 = 0#64 ∧ ∃ ms' es' f' vs,
          CoinsAt G.base (S.keep heap vs) W heap (u 0 + 24#64) ms' es' f'
            (Function.update t o (Option.some (Option.some e))) (n + 1) ∧
          (∀ s ∈ ms', Fresh G.base start heap ms s) ∧ (∀ s ∈ es', Fresh G.base start heap es s) ∧
          (∀ s ∈ vs, Fresh G.base start heap [] s) ∧ ∀ s ∈ vs, Away s (ms' ++ es')) := by
  have before := now.world.still
  have skirts := now.skirts
  delta cacheAddWrites cacheAddHolds at *
  xgo_resume 88
  xgo_run
  have ⟨maps, entries⟩ := pool.split
  refine leads_slicePut (b := spendKey o) lib now maps entries coins.far (f := f) (n := n)
    ?holds ?stores ?link ?high ?clear ?forward ?low ?high_ ?top ?thread ?deep ?sub ?use ?inner
    ?cheap ?key ?code ?rest
  case code => exact cache
  case holds =>
    simp only [↓readPut]
    refine lib.same coins.map (maps.same
      (w := [(u 4 + 18446744073709551520#64, 96)]) ?_ ?_) <;> xgo_side
  case key =>
    refine .trans ?_ key
    copy_outpoint
  case rest =>
    xgo_next q' heap' ⟨others, bytes, ms', ⟨maps', away', new'⟩, holds'⟩
    have some' := here.some
    have cells' := here.cells
    xgo_run
    rw [ite_eq_right some_]
    xgo_run
    xgo_return
    have store : Changes [(u 0 + 88#64, 8)] heap'
        (Btcd.RiscV.storeLE 8 heap' (u 0 + 88#64) (readLE heap (u 0 + 88#64) 8 +
          (BitVec.ofNat 64 out.scriptPubKey.code.val.length + 40#64))) := by region
    generalize Btcd.RiscV.storeLE 8 heap' (u 0 + 88#64) (readLE heap (u 0 + 88#64) 8 +
      (BitVec.ofNat 64 out.scriptPubKey.code.val.length + 40#64)) = last at *
    obtain ⟨after, both⟩ := now.commit (maps'.join others) (store.mono (by simp))
    have ⟨maps'', others'⟩ := both.split
    have off_a : Away (a, 40) [(u 0 + 88#64, 8)] := fun t mem =>
      near t (by rw [List.mem_singleton.mp mem]; simp)
    have off_z : Away (z, out.scriptPubKey.code.val.length) [(u 0 + 88#64, 8)] := fun t mem =>
      side t (by rw [List.mem_singleton.mp mem]; simp)
    have kept (s : Word × Nat) (mem : s ∈ cacheAddHolds (u 4) (u 0) a z
        out.scriptPubKey.code.val.length) (one : Away s [(u 4 + 18446744073709551520#64, 96)])
        (two : Away s [(u 0 + 88#64, 8)]) : Same s heap last := fun x hit => by
      refine (same_off store two x hit).trans ?_
      refine (spares s mem x hit (outside_iff.mpr ?_)).trans ?_
      · intro q write other
        obtain rfl := List.mem_singleton.mp write
        exact one _ (.head _) x hit ((show Part (u 4 + 18446744073709551528#64, 64)
          (u 4 + 18446744073709551520#64, 96) by region) x other)
      · exact same_off (w := [(u 4 + 18446744073709551520#64, 96)]) (by region) one x hit
    have keep_a : Same (a, 40) heap last :=
      kept _ (by simp [cacheAddHolds]) (fun t mem => near t (by
        rw [List.mem_singleton.mp mem]; exact .head _)) off_a
    have keep_z : Same (z, out.scriptPubKey.code.val.length) heap last :=
      kept _ (by simp [cacheAddHolds]) (fun t mem => side t (by
        rw [List.mem_singleton.mp mem]; exact .tail _ (.head _))) off_z
    have old : CoinsAt G.base (S.keep last [(z, out.scriptPubKey.code.val.length)]) W heap
        (u 0 + 24#64) ms es f t n :=
      (RV64.Go.extends_keep after.world.still).coins coins
    have entry : CoinEntryAt G.base (S.keep last [(z, out.scriptPubKey.code.val.length)]) last a
        e :=
      ((RV64.Go.extends_more before after.world.still (fun s mem => ⟨s, mem, .refl⟩)
        fun s mem => List.mem_singleton.mp mem ▸ keep_z).coinEntry here).same keep_a
    have far_es : Away (a, 40) es := fun s mem => (others.away s mem (a, 40) (by simp)).symm
    refine ⟨?_, ?_, ms', (a, 40) :: es, Function.update f (spendKey o) (some a),
      [(z, out.scriptPubKey.code.val.length)], ?coins, ?f1, ?f2, ?f3, ?f4⟩
    case coins =>
      refine old.add (fun s mem => same_trans (bytes s mem) (same_off store fun t one => ?_))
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
    all_goals trivial
  all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The new entry at `a` has its amount and its copy of the script at `z`. The function stores
the height and the flags. -/
private theorem leads_cachePut {u q : Nat → Word} {start heap : Memory} {a z : Word}
    (lib : MapSliceLibrary G W D) (cache : Linked G.p BtcdCacheAMD64.image heap)
    (ready : Ready G S u start [(u 4 + 8#64, 64), (u 0 + 88#64, 8)] [] (D + 96)
      (cacheAddCost G W out n))
    (mid : Midway G 88 u start q heap)
    (now : Now G.base S
      ⟨u 4, [(u 4 + 8#64, 64), (u 0 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, start⟩
      (u 4 + 18446744073709551520#64) D
      (cacheAddWrites (u 4) (u 0) a z out.scriptPubKey.code.val.length)
      (cacheAddHolds (u 4) (u 0) a z out.scriptPubKey.code.val.length)
      [(z, out.scriptPubKey.code.val.length), (a, 40)] (W.total n) heap)
    (pool : Pool G.base S
      ⟨u 4, [(u 4 + 8#64, 64), (u 0 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, start⟩
      (u 4 + 18446744073709551520#64)
      (cacheAddHolds (u 4) (u 0) a z out.scriptPubKey.code.val.length) (ms ++ es) heap)
    (stack : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551520#64, 96))
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 64))
    (total : Owned (reads G.p) (writes G.p) 8 (u 0 + 88#64, 8))
    (cells : Owned (reads G.p) (writes G.p) 8 (a, 40)) (some_ : a ≠ 0#64)
    (array : Owned (reads G.p) (writes G.p) 1 (z, out.scriptPubKey.code.val.length))
    (sides : Away (u 4 + 18446744073709551520#64, 96) [(u 4 + 8#64, 64), (u 0 + 88#64, 8)])
    (near : Away (a, 40) [(u 4 + 18446744073709551520#64, 96), (u 4 + 8#64, 64),
      (u 0 + 88#64, 8), (u 4, 8)])
    (side : Away (z, out.scriptPubKey.code.val.length) [(a, 40),
      (u 4 + 18446744073709551520#64, 96), (u 4 + 8#64, 64), (u 0 + 88#64, 8), (u 4, 8)])
    (self : readLE heap (u 4 + 48#64) 8 = u 0)
    (slot : readLE heap (u 4 + 18446744073709551600#64) 8 = a)
    (first : readLE heap (u 4 + 64#64) 1 = if base then 1#64 else 0#64)
    (at_ : readLE heap (u 4 + 68#64) 4 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (amount : readLE heap a 8 = BitVec.ofNat 64 out.value.toNat)
    (script : readLE heap (a + 8#64) 8 = z)
    (len : readLE heap (a + 16#64) 8 = BitVec.ofNat 64 out.scriptPubKey.code.val.length)
    (cap : readLE heap (a + 24#64) 8 = BitVec.ofNat 64 out.scriptPubKey.code.val.length)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (copied : Symbolic.Bytes heap z out.scriptPubKey.code.val)
    (coins : CoinsAt G.base S W heap (u 0 + 24#64) ms es f t n)
    (key : keyAt heap (u 4 + 8#64) 36 = spendKey o)
    (new : ∀ s ∈ [(a, 40)], Fresh G.base start heap es s)
    (fresh : ∀ s ∈ [(z, out.scriptPubKey.code.val.length)], Fresh G.base start heap [] s)
    (at3 : q 3 = a) :
    Leads G.p G.lib ⟨0x7bd7ff#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CacheAddBase, u, g₀, start, fs⟩
        ([(u 4 + 8#64, 64), (u 0 + 88#64, 8)] ++ (ms ++ es)) (cacheAddCost G W out n)
        fun q heap => q 0 = 0#64 ∧ q 3 = 0#64 ∧ ∃ ms' es' f' vs,
          CoinsAt G.base (S.keep heap vs) W heap (u 0 + 24#64) ms' es' f'
            (Function.update t o (Option.some (Option.some
              ⟨⟨out, height, base⟩, false, true, true⟩))) (n + 1) ∧
          (∀ s ∈ ms', Fresh G.base start heap ms s) ∧ (∀ s ∈ es', Fresh G.base start heap es s) ∧
          (∀ s ∈ vs, Fresh G.base start heap [] s) ∧ ∀ s ∈ vs, Away s (ms' ++ es')) := by
  have before := now.world.still
  have skirts := now.skirts
  delta cacheAddWrites cacheAddHolds at *
  rcases Bool.eq_false_or_eq_true base with flag | flag
  all_goals
    simp only [flag, Bool.false_eq_true, ↓reduceIte] at first
    xgo_resume 88
    xgo_run 253
    generalize memory : Btcd.RiscV.storeLE 1 _ (a + 36#64) _ = last
    have stores : Changes [(a, 40)] heap last := by
      rw [← memory]
      region
    have high : readLE last (a + 32#64) 4 = BitVec.ofNat 64 height := by
      rw [← memory]
      simp only [readMemory]
      exact height_kept low
    have flags : readLE last (a + 36#64) 1 =
        BitVec.ofNat 64 (flagByte ⟨⟨out, height, base⟩, false, true, true⟩) := by
      rw [← memory, flag]
      simp only [readMemory]
      rfl
    rw [memory] at cache
    have off : ∀ s ∈ [(u 4 + 18446744073709551520#64, 96), (u 4 + 8#64, 64),
        (u 0 + 88#64, 8), (u 4, 8)], Away s [(a, 40)] := fun s mem t one => by
      obtain rfl := List.mem_singleton.mp one
      exact Apart.symm (near s mem)
    have off_z : Away (z, out.scriptPubKey.code.val.length) [(a, 40)] := fun t one => by
      obtain rfl := List.mem_singleton.mp one
      exact side _ List.mem_cons_self
    have still_frame : Same (u 4 + 18446744073709551520#64, 96) heap last :=
      same_off stores (off _ (.head _))
    have still_args : Same (u 4 + 8#64, 64) heap last :=
      same_off stores (off _ (.tail _ (.head _)))
    obtain ⟨now', pool'⟩ := now.commit pool (stores.mono (by simp))
    have entry : CoinEntryAt G.base (S.keep last [(z, out.scriptPubKey.code.val.length)]) last a
        ⟨⟨out, height, base⟩, false, true, true⟩ :=
      { some := some_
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
          simp only [readMemory, true_and]
          exact ⟨le_rfl, by omega⟩⟩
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
    refine leads_cacheInsert (e := ⟨⟨out, height, base⟩, false, true, true⟩) lib cache ready
      (by xgo_midway) now' pool' le_rfl stack args total sides near side ?self ?slot some_ cells
      entry ?cap (coins.same lib.toCoinMapRules ms_same es_same) ?key
      (fun s mem => (new s mem).last (now'.held s (by
        obtain rfl := List.mem_singleton.mp mem
        exact .tail _ (.head _))))
      (fun s mem => (fresh s mem).last (now'.held s (by
        obtain rfl := List.mem_singleton.mp mem
        exact .head _)))
      ?at3
    case self => exact (still_args.read (by region)).trans self
    case slot => exact (still_frame.read (by region)).trans slot
    case cap =>
      rw [← memory]
      simp only [readMemory]
    case key => exact (key_same (by region)).trans key
    all_goals simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- The cache is at RAX and the output at RBX. RCX says whether the transaction is a coinbase,
and RDI has the height. The outpoint is on the stack. The new entry has its own copy of the
script, which is an input from then on. -/
theorem leads_cacheAdd (rt : Runtime G) (tokens : TokenLibrary G) (table : OpcodeRecords G S)
    (lib : MapSliceLibrary G W D) (room : G.deep + 400 ≤ D)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (byte : Constant S btcdAMD64ByteTypeBase btcdAMD64ByteType)
    (sigs : Linked G.p BtcdSigOpsAMD64.image m) (scripts : Linked G.p BtcdScriptAMD64.image m)
    (cache : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 64), (r 0 + 88#64, 8)] (ms ++ es) (D + 96)
      (cacheAddCost G W out n))
    (able : ∀ s ∈ ms ++ es, Able G.base S s) (apart : ∀ s ∈ ms ++ es, Away s [(r 4, 8)])
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 64))
    (total : Owned (reads G.p) (writes G.p) 8 (r 0 + 88#64, 8))
    (coins : CoinsAt G.base S W m (r 0 + 24#64) ms es f t n) (output : OutputAt G.base S (r 3) out)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (first : (r 1).setWidth 8 = if base then 1#8 else 0#8)
    (at_ : r 7 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (key : keyAt m (r 4 + 8#64) 36 = spendKey o) :
    Leads G.p G.lib ⟨btcdAMD64CacheAddBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CacheAddBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 64), (r 0 + 88#64, 8)] ++ (ms ++ es)) (cacheAddCost G W out n)
        fun q heap => q 0 = 0#64 ∧ q 3 = 0#64 ∧ ∃ ms' es' f' vs,
          CoinsAt G.base (S.keep heap vs) W heap (r 0 + 24#64) ms' es' f'
            (t.put o ⟨out, height, base⟩) (n + 1) ∧
          (∀ s ∈ ms', Fresh G.base m heap ms s) ∧ (∀ s ∈ es', Fresh G.base m heap es s) ∧
          (∀ s ∈ vs, Fresh G.base m heap [] s) ∧ ∀ s ∈ vs, Away s (ms' ++ es')) := by
  have pool := ready.pool (l := []) (hs := ms ++ es) able apart (n := 96) (by omega) rfl
  have ready' := ready.known (l := []) (hs := ms ++ es)
  clear ready able apart
  have enough : cacheAddCost G W out n =
      4 * G.fee + 2 * out.scriptPubKey.code.val.length + W.total n := rfl
  xgo_start 88
  replace now := now.widen (hs := ms ++ es)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  obtain ⟨shown, own, value, slice, text⟩ := output
  replace shown : Shown (reads G.p) 8 _ := shown
  obtain ⟨cap, space, roomy, big⟩ := slice.room
  have len := slice.len
  simp only [BitVec.add_assoc, addLiterals] at len space
  xgo_run
  xgo_keep pool leads_unspendable rt tokens table sigs with q heap judged
  replace coins := coins.same lib.toCoinMapRules (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 4 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes
  unfold CoinTable.put
  dsimp only
  xgo_run
  by_cases away_ : leftOut out.scriptPubKey.code.val
  · rw [ite_eq_left away_] at judged ⊢
    rw [judged, ite_eq_right (by decide)]
    xgo_run
    xgo_return
    refine ⟨trivial, trivial, ms, es, f, [], ?c, ?one, ?two, ?three, ?four⟩
    case c =>
      exact (RV64.Go.extends_keep now.world.still).coins
        (coins.grow lib.toCoinMapRules (Nat.le_succ n))
    case one => exact pool.split.1.fresh m
    case two => exact pool.split.2.fresh m
    case three => exact fun _ mem => nomatch mem
    case four => exact fun _ mem => nomatch mem
  rw [ite_eq_right away_] at judged ⊢
  rw [judged, ite_eq_left rfl]
  have size : readLE S.start 0xa59500#64 8 = 40#64 := type.read 0 8 40 (by decide)
  have own_ : Within S.I (0xa59500#64, 48) := type.own
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.newObject S _ _ _ _ 40 8 with y heap ⟨made, cells, zeros⟩
  replace pool := pool.cons_stores was able (by region) made
  replace coins := coins.same lib.toCoinMapRules (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 4 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes was able
  have kind : Within S.I (0x9c8d00#64, 48) := byte.own
  have width : readLE S.start 0x9c8d00#64 8 = 1#64 := byte.read 0 8 1 (by decide)
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.makeSlice S _ _ _ _ 1 out.scriptPubKey.code.val.length
    out.scriptPubKey.code.val.length 1 with z heap ⟨made', cells', -⟩
  have side : Away (z 0, 1 * out.scriptPubKey.code.val.length) [(y 0, 40),
      (r 4 + 18446744073709551520#64, 96), (r 4 + 8#64, 64), (r 0 + 88#64, 8), (r 4, 8)] := by
    with_reducible assumption
  have near : Away (y 0, 40) [(r 4 + 18446744073709551520#64, 96), (r 4 + 8#64, 64),
      (r 0 + 88#64, 8), (r 4, 8)] := by with_reducible assumption
  replace pool := pool.cons_stores was able (by region) made'
  replace coins := coins.same lib.toCoinMapRules (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 4 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes was able
  rw [Nat.one_mul] at now pool made' cells' side
  have barrier := rt.flag
  xgo_run
  xgo_meet_keep pool 0x7bd7d2 [0, 1, 3] with v heap
  xgo_run 223
  replace coins := coins.same lib.toCoinMapRules (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 4 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes
  have stores : Changes [(y 0, 40)] heap (Btcd.RiscV.storeLE 8 heap (y 0 + 8#64) (z 0)) := by
    region
  have joined := now.commit pool (stores.mono (by simp))
  have done : ∀ (q' : Nat → Word) (g' : Flags) (last : Memory), Midway G 88 r m q' last →
      Now G.base S
        ⟨r 4, [(r 4 + 8#64, 64), (r 0 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, m⟩
        (r 4 + 18446744073709551520#64) D
        (cacheAddWrites (r 4) (r 0) (y 0) (z 0) out.scriptPubKey.code.val.length)
        (cacheAddHolds (r 4) (r 0) (y 0) (z 0) out.scriptPubKey.code.val.length)
        [(z 0, out.scriptPubKey.code.val.length), (y 0, 40)] (W.total n) last →
      Pool G.base S
        ⟨r 4, [(r 4 + 8#64, 64), (r 0 + 88#64, 8)] ++ (ms ++ es), cacheAddCost G W out n, m⟩
        (r 4 + 18446744073709551520#64)
        (cacheAddHolds (r 4) (r 0) (y 0) (z 0) out.scriptPubKey.code.val.length)
        (ms ++ es) last →
      Linked G.p BtcdCacheAMD64.image last →
      (∀ s ∈ [(y 0, 40), (r 4 + 18446744073709551528#64, 88), (r 4 + 8#64, 64),
        (r 0 + 88#64, 8), (r 4, 8)], Same s (Btcd.RiscV.storeLE 8 heap (y 0 + 8#64) (z 0)) last) →
      (∀ s ∈ ms ++ es, Same s heap last) →
      Symbolic.Bytes last (z 0) out.scriptPubKey.code.val → q' 3 = y 0 →
      Leads G.p G.lib ⟨0x7bd7ff#64, q', g', last, fs⟩
        (Returned G ⟨btcdAMD64CacheAddBase, r, g, m, fs⟩
          ([(r 4 + 8#64, 64), (r 0 + 88#64, 8)] ++ (ms ++ es)) (cacheAddCost G W out n)
          fun q heap => q 0 = 0#64 ∧ q 3 = 0#64 ∧ ∃ ms' es' f' vs,
            CoinsAt G.base (S.keep heap vs) W heap (r 0 + 24#64) ms' es' f'
              (Function.update t o (Option.some (Option.some
              ⟨⟨out, height, base⟩, false, true, true⟩))) (n + 1) ∧
            (∀ s ∈ ms', Fresh G.base m heap ms s) ∧ (∀ s ∈ es', Fresh G.base m heap es s) ∧
            (∀ s ∈ vs, Fresh G.base m heap [] s) ∧ ∀ s ∈ vs, Away s (ms' ++ es')) := by
    intro q' g' last mid' now' pool' cache' kept pbytes copied at3
    refine leads_cachePut (f := f) (a := y 0) (z := z 0) lib cache' ready' mid' now' pool' frame
      args total cells ?nonzero cells' ?sides near side ?self ?slot ?first ?atHeight low ?amount
      ?pointer ?lenCell ?capCell small copied ?heldCoins ?spotKey ?newCell ?newArray at3
    case nonzero => exact Fresh.ne_zero made (by omega)
    case sides => exact fun t mem => away t (List.mem_append_left [(r 4, 8)] mem)
    all_goals
      have cell := kept (y 0, 40) (.head _)
      have slots := kept (r 4 + 18446744073709551528#64, 88) (.tail _ (.head _))
      have passed := kept (r 4 + 8#64, 64) (.tail _ (.tail _ (.head _)))
    case self => exact (passed.read (by region)).trans (by simp only [readMemory])
    case slot => exact (slots.read (by region)).trans (by simp only [readMemory])
    case first =>
      refine (passed.read (by region)).trans ?_
      simp only [readMemory]
      rw [show BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 (r 1)) >>> 0) =
        BitVec.setWidth 8 (r 1) by simp [BitVec.setWidth_setWidth_of_le], first]
      cases base <;> rfl
    case atHeight =>
      refine (passed.read (by region)).trans ?_
      simp only [readMemory]
      exact height_kept low
    case amount => exact (cell.read (by region)).trans (by simp only [readMemory])
    case pointer => exact (cell.read (by region)).trans (by simp only [readMemory])
    case lenCell => exact (cell.read (by region)).trans (by simp only [readMemory])
    case capCell => exact (cell.read (by region)).trans (by simp only [readMemory])
    case heldCoins =>
      exact coins.same lib.toCoinMapRules (fun s mem => pbytes s (List.mem_append_left _ mem))
        fun s mem => pbytes s (List.mem_append_right _ mem)
    case spotKey =>
      have part : Part (r 4 + 8#64, 36) (r 4 + 8#64, 64) := by region
      have write : Same (r 4 + 8#64, 36) heap (Btcd.RiscV.storeLE 8 heap (y 0 + 8#64) (z 0)) :=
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
  by_cases eq : z 0 = readLE S.start (r 3 + 8#64) 8
  · rw [ite_eq_left eq]
    have copied : Symbolic.Bytes (Btcd.RiscV.storeLE 8 heap (y 0 + 8#64) (z 0)) (z 0)
        out.scriptPubKey.code.val := by
      have source : Symbolic.Bytes (Btcd.RiscV.storeLE 8 heap (y 0 + 8#64) (z 0))
          (readLE S.start (r 3 + 8#64) 8) out.scriptPubKey.code.val :=
        text.bytes joined.1.world.still
      rwa [← eq] at source
    refine done _ _ _ (by xgo_midway) (joined.1.less (fun s mem => ⟨s, mem, .refl⟩)
        (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega))
      joined.2 (by with_reducible assumption)
      (fun _ _ _ _ => rfl) (fun s mem => same_off stores fun t one => ?_) copied
      (by simp only [↓readPut])
    obtain rfl := List.mem_singleton.mp one
    exact pool.away s mem _ (.tail _ (.head _))
  · rw [ite_eq_right eq]
    xgo_run
    have still₁ := joined.1.world.still
    have source : Away (z 0, out.scriptPubKey.code.val.length)
        [(readLE S.start (r 3 + 8#64) 8, out.scriptPubKey.code.val.length)] :=
      fun s mem x hit other =>
      (now.able _ (.head _) x hit).2.2 (text.own x (List.mem_singleton.mp mem ▸ other))
    have now₁ := now.input text.own
    have pool₁ := pool.input text.own
    have still₂ : Still S.I S.start
        (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap (y 0 + 8#64) (z 0))
          (r 4 + 18446744073709551520#64) 8116218#64) :=
      (joined.1.stores (by region)).world.still
    xgo_keep pool₁ rt.memmove S _ _ _ _ out.scriptPubKey.code.val.length with v' last copy
    · exact text.shown
    have copied : Symbolic.Bytes last (z 0) out.scriptPubKey.code.val :=
      Symbolic.Bytes.copy (text.bytes still₂) le_rfl copy
    have ret : Changes [(r 4 + 18446744073709551520#64, 8)]
        (Btcd.RiscV.storeLE 8 heap (y 0 + 8#64) (z 0))
        (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap (y 0 + 8#64) (z 0))
          (r 4 + 18446744073709551520#64) 8116218#64) := by
      region
    have kept (s t : Word × Nat) (mem : t ∈ cacheAddHolds (r 4) (r 0) (y 0) (z 0)
        out.scriptPubKey.code.val.length) (part : Part s t)
        (one : Away t [(z 0, out.scriptPubKey.code.val.length)])
        (two : Away s [(r 4 + 18446744073709551520#64, 8)]) :
        Same s (Btcd.RiscV.storeLE 8 heap (y 0 + 8#64) (z 0)) last := fun x hit =>
      (spares t (.tail _ mem) x (part x hit) (outside_iff.mpr fun q w other =>
        one q w x (part x hit) other)).trans (same_off ret two x hit)
    xgo_run 223
    refine done _ _ _ (by xgo_midway) (now.less (w' := cacheAddWrites (r 4) (r 0) (y 0) (z 0)
        out.scriptPubKey.code.val.length)
      (l' := cacheAddHolds (r 4) (r 0) (y 0) (z 0) out.scriptPubKey.code.val.length)
      (n' := [(z 0, out.scriptPubKey.code.val.length), (y 0, 40)]) (d := D) (k' := W.total n)
      (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, .tail _ mem, .refl⟩)
      (fun s mem => ⟨s, mem, .refl⟩) le_rfl (by omega))
      (pool₁.less fun s mem => ⟨s, .tail _ mem, .refl⟩) (by with_reducible assumption)
      (fun s mem => ?_) bytes copied ?at3
    case at3 => simp only [↓readPut]
    have far (t : Word × Nat) (mem : t ∈ [(y 0, 40), (r 4 + 18446744073709551520#64, 96),
        (r 4 + 8#64, 64), (r 0 + 88#64, 8), (r 4, 8)]) :
        Away t [(z 0, out.scriptPubKey.code.val.length)] := fun u one => by
      obtain rfl := List.mem_singleton.mp one
      exact Apart.symm (side t mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · refine kept _ (y 0, 40) (by simp [cacheAddHolds]) .refl (far _ (.head _))
        fun u one => ?_
      obtain rfl := List.mem_singleton.mp one
      exact fun x hit other => near _ (.head _) x hit (Part.head (by omega) x other)
    · refine kept _ (r 4 + 18446744073709551520#64, 96) (by simp [cacheAddHolds])
        (by region) (far _ (.tail _ (.head _))) fun u one => ?_
      obtain rfl := List.mem_singleton.mp one
      region
    · refine kept _ (r 4 + 8#64, 64) (by simp [cacheAddHolds]) .refl
        (far _ (.tail _ (.tail _ (.head _)))) fun u one => ?_
      obtain rfl := List.mem_singleton.mp one
      region
    · refine kept _ (r 0 + 88#64, 8) (by simp [cacheAddHolds]) .refl
        (far _ (.tail _ (.tail _ (.tail _ (.head _))))) fun u one => ?_
      obtain rfl := List.mem_singleton.mp one
      exact fun x hit other =>
        away _ (.tail _ (.head _)) x (Part.head (by omega) x other) hit
    · refine kept _ (r 4, 8) (by simp [cacheAddHolds]) .refl
        (far _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) fun u one => ?_
      obtain rfl := List.mem_singleton.mp one
      region

end BtcLean.Impl.ISA.X86.Chain
