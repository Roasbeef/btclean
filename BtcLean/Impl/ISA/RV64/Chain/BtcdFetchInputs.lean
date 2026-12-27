import BtcLean.Impl.ISA.RV64.Chain.BtcdLoadList
import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedAll

/-!
  # The coins for a block of btcd on RV64

  Checked claims:
  * `leads_fetchInputs`: `(*UtxoViewpoint).fetchInputUtxos` puts the coins into the view that the
    inputs of a block need.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {M : PlaceView}
  {A : Activation} {r : Nat → Word} {m : Memory} {n n' height room : Nat} {p d : Word}
  {hs cs N : List (Word × Nat)} {bs : List Word} {B : BtcLean.Block} {t : CoinTable}
  {U : OutPoint → Option Coin} {l : List OutPoint}

/-- Loading the coins for a block takes at most this much from the heap. -/
def fetchInputsCost (G : Program) (V : CoinMapView) (C : CacheView) (M : PlaceView)
    (txs : List Tx) (n n' k : Nat) : Nat :=
  needAllCost G V M txs n + loadAllCost G V C (needKeys txs n) n' k

set_option maxRecDepth 65536 in
/-- The view is at X10, the cache is at X11, and the btcutil.Block is at X12. -/
theorem leads_fetchInputs (lib : CoinRuntime G V) (blocks : BlockLibrary G)
    (places_ : PlaceLibrary G M) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (code : CoinCode G.p m) {depth : Nat} (deep : G.deep + 1192 ≤ depth)
    (deep' : C.deep + 80 ≤ depth)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] ([(r 10, 8), (r 12 + 64#64, 4)] ++ (hs ++ cs))
      (depth + 48) (fetchInputsCost G V C M B.txs.val n n'
        (t.needAll B.txs.val height).2.length))
    (able : ∀ s ∈ hs ++ cs, Able G S s)
    (apart : ∀ s ∈ hs ++ cs, Away s [(r 10, 8), (r 12 + 64#64, 4)]) (far : ∀ s ∈ hs, Away s cs)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (view : Shown G.p.readable 8 (r 10, 8)) (map : readLE m (r 10) 8 = p)
    (block : BlockBoxAt G S (r 12) B) (at_ : readLE m (r 12 + 64#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (coins : BlockCoins G S V m p bs B.txs.val hs t n)
    (holds : C.holds S m (r 11) cs U n')
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 12 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ B.txs.val, Bounded tx) (some_ : B.txs.val ≠ [])
    (few : B.txs.val.length < 2 ^ 24) (most : inCount B.txs.val.tail < 2 ^ 24) :
    Leads G.p G.lib ⟨0x2f3460#64, r, m⟩
      (Returned G ⟨0x2f3460#64, r, m⟩ ([(r 2 + 8#64, 24)] ++ (hs ++ cs))
        (fetchInputsCost G V C M B.txs.val n n' (t.needAll B.txs.val height).2.length)
        fun q heap => q 10 = 0#64 ∧ q 11 = 0#64 ∧ LoadListResult G S V C m p (r 11) bs B.txs.val hs
          cs (needKeys B.txs.val n) n' U (t.needAll B.txs.val height) heap) := by
  have pool := ready.pool able apart (n := 48) (by omega) rfl
  have ready' := ready.known
  have fresh : ∀ s ∈ hs ++ cs, Fresh G m m (hs ++ cs) s := pool.fresh m
  clear ready able apart
  have whole := code
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 48
  replace now := now.widen (hs := hs ++ cs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  have before := now
  refine leads_renew now pool.split.1 pool.split.2 far
    (leads_needAll (S := S) (hs := hs) (n := n) (height := height) (t := t) (p := p) (bs := bs)
      (B := B) lib blocks gl places_ ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ low ?_ ?_ small some_ few most) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?rest
  case rest =>
    go_next q mid ⟨pool, other, bytes, hs₁, room, coins, list, le, len, cap, fresh', off⟩
    generalize t.needAll B.txs.val height = x at *
    obtain ⟨poolH, farH, freshH⟩ := pool _ fresh'
    have made := list.made
    dsimp only at made
    obtain ⟨poolN, farN, -⟩ := pool [(q 10, 36 * room)] fun s mem =>
      List.mem_singleton.mp mem ▸ made.more (by simp)
    have fresh₂ : Fresh G m mid [] (q 10, 36 * room) :=
      made.chain (fun _ mem => nomatch mem) (before.stores (by region)).live
    have length : x.2.length < 2 ^ 31 := by omega
    go_run
    refine leads_callLoad (d := q 10) (room := room) (os := x.2) (t := x.1) (p := p) (bs := bs)
      (n := needKeys B.txs.val n) (n' := n') (U := U) (v := r 10) (c := r 11) lib cache gl now poolH
      other poolN farH (fun s mem t one => ?_)
      ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ coins (cache.same holds bytes)
      ⟨list.cells, list.keys, list.fits, list.small, fresh₂⟩ length
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep' ?_ ?_ ?_ ?_ ?_ ?_ view ?_ ?_ ?last
    case last =>
      go_next q' heap ⟨zero, zero', result⟩
      go_run
      go_return
      refine ⟨trivial, trivial, result.trace (m' := mid) fun s mem => ?_⟩
      exact (List.mem_append.mp mem).elim
        (fun mem => (freshH s mem).more fun _ => List.mem_append_left _)
        fun mem => (fresh s (List.mem_append_right _ mem)).last (other.held s mem)
    case refine_1 =>
      exact (List.mem_append.mp mem).elim (off s · t one) fun mem => (farN t one s mem).symm
    case refine_14 =>
      unfold fetchInputsCost
      omega
    case refine_16 =>
      simp only [readMemory]
    all_goals go_side
  case refine_1 =>
    refine now.ready_pool pool.split.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
    exact Nat.le_add_right _ _
  case refine_2 => exact pool.split.1.able
  case refine_3 =>
    exact (pool.split.1.less (qs := [(r 10, 8), (r 12 + 64#64, 4)]) (by region)).away
  case refine_6 =>
    go_side
    simp only [readMemory]
  case refine_8 =>
    go_side
    simp only [readMemory]
  case refine_9 =>
    exact coins.same lib.maps (pool.split.1.same (w := [(r 2 + 18446744073709551568#64, 48),
      (r 2 + 8#64, 24)]) (by region) (by region))
  case refine_17 => exact Nat.le_add_right _ _
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
