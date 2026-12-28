import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedMake
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxMap

/-!
  # The coins that btcd needs for a block on RV64

  Checked claims:
  * `leads_needAll`: `findInputsToFetch` puts outputs of the block into the view and returns the
    outpoints to load from the cache.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {r : Nat → Word} {m : Memory}
  {n height : Nat} {p : Word} {hs : List (Word × Nat)} {bs : List Word} {B : BtcLean.Block}
  {t : CoinTable}

/-- The view has at most this many keys after the search for the coins of a block. -/
def needKeys (txs : List Tx) (n : Nat) : Nat := n + inCount txs.tail * outCount txs

/-- The search takes at most this much from the heap. -/
def needAllCost (G : Program) (V : CoinMapView) (M : PlaceView) (txs : List Tx) (n : Nat) : Nat :=
  2 * G.fee + 72 * txs.length + placesCost G M txs.length txs +
    inCount txs.tail * needCost G V txs (needKeys txs n) (inCount txs.tail)

/-- The result of the search. The view has the coins `x.1`, and the array at `q 10` has the
outpoints `x.2`. -/
def NeedAllResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (n : Nat)
    (x : CoinTable × List OutPoint) (q : Nat → Word) (heap : Memory) : Prop :=
  ∃ hs' room, BlockCoins G S V heap p bs txs hs' x.1 (needKeys txs n) ∧
    NeedAt G ⟨0#64, [], 0, m⟩ (q 10) room x.2 heap ∧ x.2.length ≤ inCount txs.tail ∧
    q 11 = BitVec.ofNat 64 x.2.length ∧ q 12 = BitVec.ofNat 64 room ∧
    (∀ s ∈ hs', Fresh G m heap hs s) ∧ ∀ s ∈ hs', Away s [(q 10, 36 * room)]

set_option maxRecDepth 65536 in
/-- The view is at X10 and the btcutil.Block is at X11. -/
theorem leads_needAll (lib : CoinRuntime G V) (blocks : BlockLibrary G)
    (gl : CoinInputs G S) (places_ : PlaceLibrary G M) (code : CoinCode G.p m)
    (ready : Ready G S r m [(r 2 + 8#64, 16)] ([(r 10, 8), (r 11 + 64#64, 4)] ++ hs)
      (G.deep + 1192) (needAllCost G V M B.txs.val n))
    (able : ∀ s ∈ hs, Able G S s) (apart : ∀ s ∈ hs, Away s [(r 10, 8), (r 11 + 64#64, 4)])
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (view : Shown G.p.readable 8 (r 10, 8)) (map : readLE m (r 10) 8 = p)
    (block : BlockBoxAt G S (r 11) B) (at_ : readLE m (r 11 + 64#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (coins : BlockCoins G S V m p bs B.txs.val hs t n)
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 11 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ B.txs.val, Bounded tx) (some_ : B.txs.val ≠ [])
    (few : B.txs.val.length < 2 ^ 24) (most : inCount B.txs.val.tail < 2 ^ 24) :
    Leads G.p G.lib ⟨0x2f89c8#64, r, m⟩
      (Returned G ⟨0x2f89c8#64, r, m⟩ ([(r 2 + 8#64, 16)] ++ hs) (needAllCost G V M B.txs.val n)
        (NeedAllResult G S V m p bs B.txs.val hs n (t.needAll B.txs.val height))) := by
  have pool := ready.pool able apart (n := 608) (by omega) rfl
  have ready' := ready.known
  have fresh : ∀ s ∈ hs, Fresh G m m hs s := pool.fresh m
  have shown := block.shown
  have rows := block.txs
  have limits : Within S.I (0x5e2ae8#64, 1200) := gl.gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5e2ae8#64, 1200) := gl.gl.limitsShown
  have ctrl : readLE S.start 0x5e2b70#64 8 = 0x8080808080808080#64 :=
    gl.gl.limits.read 136 8 0x8080808080808080 (by decide)
  have enough : G.fee ≤ needAllCost G V M B.txs.val n := by
    unfold needAllCost
    omega
  clear ready able apart
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 608
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  iterate 4
    rw [ite_eq_right (by simp)]
    go_run
  go_keep pool blocks.rand with q heap _
  have bytes₁ := bytes
  go_run
  go_keep pool leads_blockTransactions (b := B) with q' heap' ⟨list, count, cap, room, fit, high⟩
  have bytes₂ := bytes
  go_run 0xea
  let w : List (Word × Nat) := [(r 2 + 18446744073709551008#64, 608), (r 2 + 8#64, 16)]
  refine leads_name (fun last => CoinCode G.p last ∧ Changes w heap' last ∧
    NeedKept r (r 10) (r 11) (S.data (r 11 + 72#64)) height B.txs.val.length cap p last ∧
    M.holds last (r 2 + 18446744073709551568#64) [(r 2 + 18446744073709551568#64, 48),
      (r 2 + 18446744073709551200#64, 328)] (fun _ => none) 0)
    ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, by region, ?_, ?_⟩ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  · refine places_.empty (by region) ?_ ?_ ?_ ?_ ?_
    · simp only [readMemory]
    · simp only [BitVec.add_assoc, addLiterals, readMemory]
    · refine zeros_of_words (n := 3) rfl fun i lt => ?_
      interval_cases i <;>
        simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]
    · simp only [readMemory]
    · refine zeros_of_words (n := 40) rfl fun i lt => ?_
      interval_cases i <;>
        simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]
  clear jumps reads sigs scripts merkle sizes sanity code
  intro last ⟨code, stores, kept, empty⟩
  have same := pool.same (by region) stores
  replace now := now.stores stores
  replace pool := pool.stores now.able stores
  replace same := fun s mem => same_trans (same_trans (bytes₁ s mem) (bytes₂ s mem)) (same s mem)
  replace now := now.less (d := G.deep + 584) (k' := inCount B.txs.val.tail * needCost G V
    B.txs.val (needKeys B.txs.val n) (inCount B.txs.val.tail) + (G.fee + 72 * B.txs.val.length) +
      placesCost G M B.txs.val.length B.txs.val)
    (w' := (r 2 + 18446744073709551200#64, 328) :: (r 2 + 18446744073709551568#64, 48) ::
      needWrites (r 2))
    (l' := (r 2 + 18446744073709551200#64, 328) :: (r 2 + 18446744073709551568#64, 48) ::
      needHolds (r 2) (r 10) (r 11)) (by region) (by region) (n' := []) (by region) (by omega)
      (by unfold needAllCost; omega)
  have far : ∀ s ∈ hs, Away s [(r 2 + 18446744073709551568#64, 48),
      (r 2 + 18446744073709551200#64, 328)] := fun s mem =>
    ((pool.less (qs := [(r 2 + 18446744073709551568#64, 48),
      (r 2 + 18446744073709551200#64, 328)]) (by region)).away s mem)
  replace pool := pool.less (qs := needHolds (r 2) (r 10) (r 11)) (by region)
  obtain ⟨now₁, mine₁⟩ := now.unpick .nil (by region)
  obtain ⟨now₂, mine₂⟩ := now₁.unpick mine₁ (by region)
  have pos : 0 < B.txs.val.length := List.length_pos_of_ne_nil some_
  have away : Separate (needWrites (r 2)) [(r 10, 8), (r 11 + 64#64, 4)] := by
    refine ⟨?_, ?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append] <;> region
  refine leads_needPlaces (hs₀ := hs) (depth := G.deep + 584) lib places_ gl rows at_bs
    (fun tx mem => (small tx mem).1)
    (by omega) (by omega) frame away B.txs.val.length 0 _ last hs _ [] (fun _ => none)
    (Nat.zero_add _)
    ⟨code, now₂, pool, mine₂, .nil, by simpa using far, fun _ _ => away_nil,
      coins.same lib.maps same, ⟨_, empty, fun _ => rfl⟩,
      fun s mem => (fresh s mem).last (pool.held s mem)⟩ kept ?_ ?_ ?_ ?_ ?_ ?_ ?_
    fun q heap hs₁ ms₁ new₁ state kept top thread' at11 => ?_
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut]
  · simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
  · simp only [↓readPut]
  · simp only [↓readPut]
  refine leads_needMake (cap := cap) lib gl places_ pos few le_rfl frame away state kept fit
    high top thread' at11
    fun q heap new₂ d state kept list most' regs => ?_
  rw [← Nat.zero_add (inCount B.txs.val.tail * needCost G V _ _ _)] at state
  refine leads_needEach (hs₀ := hs) (N := needKeys B.txs.val n) (L := inCount B.txs.val.tail) lib gl
    places_ rows at_bs small (by omega) low le_rfl frame args view shown away most
    (B.txs.val.length - 1) 0 _ heap hs₁ new₂ d _ n t [] (by omega) state kept list most' le_rfl
    (by simp) regs fun q heap hs₂ new₃ d room x eq state kept list le top thread' at5 at10 at12 =>
      ?_
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, -, other, far, -,
    coins, -, fresh⟩ := state
  have back := kept.back
  delta needWrites needHolds at *
  go_run
  go_return
  replace eq : x = t.needAll B.txs.val height := eq
  rw [List.length_nil, Nat.zero_add] at le
  rw [← eq]
  refine ⟨hs₂, room, coins, ?_, le, ?_, ?_, fresh, fun s mem => ?_⟩ <;>
    simp only [↓readPut]
  · exact ⟨list.cells, list.keys, list.fits, list.small, list.made⟩
  · exact fun t one => far s mem t (List.mem_append_right _ one)

end BtcLean.Impl.ISA.RV64.Chain
