import BtcLean.Impl.ISA.X86.Chain.BtcdConnectEach
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoinCalls
import BtcLean.Impl.ISA.X86.Chain.Go.PlaceMap

/-!
  # The positions of the transactions of a block in btcd on x86-64

  Checked claims:
  * `leads_needPlaces`: `findInputsToFetch` stores the position of each transaction in a map.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins BoxAt CoinMapView Fresh Given Now PlaceView
  PlacesIn Pointers Pool hashKey hashKey_at same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {u : Nat → Word}
  {n height cost cost' D : Nat} {p a v b : Word} {bs : List Word} {txs : List Tx}
  {hs₀ ws : List (Word × Nat)} {depth k cap : Nat} {t : CoinTable} {start : Memory} {fs : Word}

/-- What `findInputsToFetch` writes besides the coins and the map of the positions. -/
abbrev needWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551008#64, 184), (x + 18446744073709551520#64, 40),
    (x + 18446744073709551608#64, 8), (x + 8#64, 16)]

/-- What it relies on. The view is at `v`, and the block is at `b`. -/
abbrev needHolds (x v b : Word) : List (Word × Nat) :=
  [(x + 18446744073709551008#64, 184), (x + 18446744073709551520#64, 40),
    (x + 18446744073709551608#64, 8), (x + 8#64, 16), (x, 8), (v, 8), (b + 64#64, 4)]

/-- The state of `findInputsToFetch` in its loops. The map has the positions `g`. -/
structure NeedState (G : Program) (S : Given) (V : CoinMapView) (M : PlaceView) (A : Activation)
    (x v b : Word) (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs₀ hs ms ks : List (Word × Nat)) (n : Nat) (t : CoinTable)
    (g : Hash256 → Option Nat) (c : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551008#64) depth (needWrites x) (needHolds x v b) new k
    heap
  /-- The function owns the coins and the ids. -/
  pool : Pool G.base S A (x + 18446744073709551008#64) (needHolds x v b) hs heap
  /-- It owns the map of the positions. -/
  mine : Pool G.base S A (x + 18446744073709551008#64) (needHolds x v b) ms heap
  /-- It owns other ranges. -/
  other : Pool G.base S A (x + 18446744073709551008#64) (needHolds x v b) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s (ms ++ ks)
  /-- The map is, too. -/
  off : ∀ s ∈ ms, Away s ks
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n
  /-- The map. -/
  map : ∃ f, M.holds heap (x + 18446744073709551560#64) ms f c ∧ PlacesIn f g
  /-- The coins are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G.base A.mem heap hs₀ s

/-- What the function keeps on its stack. -/
structure NeedKept (u : Nat → Word) (v b a : Word) (height len cap : Nat) (p : Word)
    (m : Memory) : Prop where
  /-- The view. -/
  view : readLE m (u 4 + 8#64) 8 = v
  /-- The block. -/
  block : readLE m (u 4 + 16#64) 8 = b
  /-- The array of the transactions. -/
  list : readLE m (u 4 + 18446744073709551528#64) 8 = a
  /-- Their number. -/
  count : readLE m (u 4 + 18446744073709551120#64) 8 = BitVec.ofNat 64 len
  /-- The capacity of the slice. -/
  room : readLE m (u 4 + 18446744073709551128#64) 8 = BitVec.ofNat 64 cap
  /-- The map of the view. -/
  map : readLE m v 8 = p
  /-- The height of the block. -/
  at_ : readLE m (b + 64#64) 4 = BitVec.ofNat 64 height

/-- Storing the positions takes at most this much from the heap. -/
def placesCost (G : Program) (M : PlaceView) (N : Nat) : List Tx → Nat
  | [] => 0
  | tx :: txs => idCost G tx + M.total N + placesCost G M N txs

set_option maxRecDepth 65536 in
/-- The loop stores the positions from the number `i` on. -/
theorem leads_needPlaces {post : State → Prop}
    (lib : CoinRuntime G V) (places : PlaceLibrary G M) (gl : CoinInputs G S)
    (rows : Pointers G.base S (BoxAt G.base S) a txs)
    (at_bs : ∀ i < txs.length, bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ txs, tx.strippedSize < 2 ^ 31) (few : txs.length < 2 ^ 31)
    (deep : G.deep + 248 ≤ depth)
    (ready : Ready G S u start [(u 4 + 8#64, 16)] [(v, 8), (b + 64#64, 4)] D cost) (big : 608 ≤ D)
    (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (hs ms new : List (Word × Nat))
      (f : Hash256 → Option Nat),
      i + j = txs.length →
    NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new
      (k + placesCost G M txs.length (txs.drop i)) p bs txs hs₀ hs ms [] n t f i heap →
    Midway G 600 u start q heap → NeedKept u v b a height txs.length cap p heap →
    q 0 = a → q 2 = BitVec.ofNat 64 i → q 3 = BitVec.ofNat 64 txs.length →
    q 1 = BitVec.ofNat 64 cap →
    (∀ q g heap hs ms new,
      NeedState G S V M ⟨u 4, ws, cost', start⟩ (u 4) v b depth new k p bs txs hs₀ hs ms [] n t
        (placeAll (txs.zipIdx.drop i) f) txs.length heap →
      Midway G 600 u start q heap → NeedKept u v b a height txs.length cap p heap →
      q 3 = BitVec.ofNat 64 txs.length →
      Leads G.p G.lib ⟨0x7c0d11#64, q, g, heap, fs⟩ post) →
    Leads G.p G.lib ⟨0x7c0d0c#64, q, g, heap, fs⟩ post := by
  induction j with
  | zero =>
    intro i q g heap hs ms new f eq state mid kept at0 at2 at3 at1 done
    obtain rfl : i = txs.length := by omega
    have code := state.code.coins
    have from_ := mid
    obtain ⟨top, base, thread, low, high, forward, back, saved⟩ := mid
    xgo_run
    rw [ite_eq_right (Int.lt_irrefl _)]
    refine done _ _ _ hs ms new ?_ from_ kept at3
    rw [List.drop_eq_nil_of_le (by simp)]
    simpa [placesCost, placeAll] using state
  | succ j ih =>
    intro i q g heap hs ms new f' eq state mid kept at0 at2 at3 at1 done
    have lt : i < txs.length := by omega
    obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, mine, other, far, off, coins,
      ⟨f, map, at_f⟩, fresh⟩ := state
    obtain ⟨shown, own', box⟩ := rows.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    obtain ⟨saved₁, saved₂, list, count, room, map', at_⟩ := kept
    delta needWrites needHolds at *
    have ready' := ready
    xgo_resume 600
    xgo_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    have cost : placesCost G M txs.length (txs.drop i) = idCost G txs[i] + M.total txs.length +
        placesCost G M txs.length (txs.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons lt, placesCost]
    have le : M.total i ≤ M.total txs.length := places.mono (by omega)
    have at_i := at_bs i lt
    xgo_run 206
    simp only [index_eight]
    xgo_run
    generalize a + BitVec.ofNat 64 (8 * i) = d at *
    refine leads_coinId (i := i) (tx := txs[i]) lib.maps now pool mine
      (fun s mem t one => far s mem t (List.mem_append_left _ one)) coins lib.rt lib.msg gl.types
      gl.types' merkle sizes ?_ (List.getElem?_eq_getElem lt) (small _ (List.getElem_mem lt)) ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ ?_ ?_ ?_ ?onward
    case onward =>
      xgo_next y here ⟨mine, bytes, ⟨hs', coins, pool, far, more, mem⟩, shown, value⟩
      xgo_run
      refine leads_placeAssign (f := f) (n := i) (b := hashKey txs[i].txid) places now mine pool
        (fun s one t two => (far t two s one).symm) (places.same map bytes) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ mem ?_ shown (hashKey_at value) ?assign
      case assign =>
        xgo_next z last ⟨pool, bytes', rest, ⟨mine, far', more'⟩, apart, slot, next⟩
        obtain ⟨now, pools, spot⟩ := now.pick (mine.join pool) (.head _) (ks := rest ++ hs')
          (fun s mem => .tail _ mem) fun s mem =>
            (List.mem_append.mp mem).elim (apart s) (far' _ (.head _) s)
        xgo_run 268
        have store : Changes [(z 0, 8)] last
          (Btcd.RiscV.storeLE 8 last (z 0) (BitVec.ofNat 64 i)) := by region
        have kept := pools.same (by region) store
        have slots : NeedKept u v b a height txs.length cap p
            (Btcd.RiscV.storeLE 8 last (z 0) (BitVec.ofNat 64 i)) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
        have value' : readLE (Btcd.RiscV.storeLE 8 last (z 0) (BitVec.ofNat 64 i)) (z 0) 8 =
            BitVec.ofNat 64 i := by simp only [readMemory]
        have back' : readLE (Btcd.RiscV.storeLE 8 last (z 0) (BitVec.ofNat 64 i)) (u 4) 8 =
            readLE start (u 4) 8 := by simp only [readMemory]
        have saved' : readLE (Btcd.RiscV.storeLE 8 last (z 0) (BitVec.ofNat 64 i))
            (u 4 + 18446744073709551608#64) 8 = u 5 := by simp only [readMemory]
        obtain ⟨now, pools⟩ := now.commit pools (store.mono (by simp))
        obtain ⟨now, pools⟩ := now.unpick pools spot
        have places_ : (txs.zipIdx.drop i) = (txs[i], i) :: txs.zipIdx.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using lt)]
          simp
        rw [places_] at done
        generalize Btcd.RiscV.storeLE 8 last (z 0) (BitVec.ofNat 64 i) = final at *
        refine ih (i + 1) _ _ final hs' ((z 0, 8) :: rest) _ _ (by omega) ⟨⟨sigs,
          scripts, merkle, sizes, code⟩, now.cheaper (by omega),
          pools.sub fun s mem => ?_, pools.sub fun s mem => ?_, .nil, ?_, fun _ _ => away_nil,
          coins.same lib.maps fun s mem => same_trans (bytes' s mem)
            (kept s (List.mem_append_right _ mem)),
          ⟨_, next final _ (fun s mem => kept s (List.mem_append_left _ mem)) value',
            at_f.set _ i⟩, fun s mem => ?_⟩ (by xgo_midway) slots ?_ ?_ ?_ ?_ done
        · simp only [List.mem_cons, List.mem_append]
          exact .inr (.inr mem)
        · exact (List.mem_cons.mp mem).elim (· ▸ .head _) fun mem =>
            .tail _ (List.mem_append_left _ mem)
        · rw [List.append_nil]
          exact fun s one t two => (far' t two s one).symm
        · exact ((more s mem).last (pools.held s (.tail _ (List.mem_append_right _ mem)))).trace
            fresh
        all_goals simp only [↓readPut]
        exact (BitVec.ofNat_add i 1).symm
      all_goals xgo_side
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
