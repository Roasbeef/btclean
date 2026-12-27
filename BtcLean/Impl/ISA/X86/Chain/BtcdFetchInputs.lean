import BtcLean.Impl.ISA.X86.Chain.BtcdLoadList
import BtcLean.Impl.ISA.X86.Chain.BtcdNeedAll

/-!
  # The coins for a block of btcd on x86-64

  Checked claims:
  * `leads_fetchInputs`: `(*UtxoViewpoint).fetchInputUtxos` puts the coins into the view that the
    inputs of a block need.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation BlockCoins CacheView CoinMapView Fresh Given
  PlaceView)
open BtcLean.Impl.ISA.RV64.Chain (Bounded LoadListResult inCount needKeys)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {M : PlaceView}
  {A : Activation} {r : Nat → Word} {m : Memory} {n n' height room : Nat} {p d : Word}
  {hs cs N : List (Word × Nat)} {bs : List Word} {B : BtcLean.Block} {t : CoinTable}
  {U : OutPoint → Option Coin} {l : List OutPoint}
  {g : Flags} {fs : Word}

/-- Loading the coins for a block takes at most this much from the heap. -/
def fetchInputsCost (G : Program) (V : CoinMapView) (C : CacheView) (M : PlaceView)
    (txs : List Tx) (n n' k : Nat) : Nat :=
  needAllCost G V M txs n + loadAllCost G V C (needKeys txs n) n' k

set_option maxRecDepth 65536 in
/-- The view is at RAX, the cache is at RBX, and the btcutil.Block is at RCX. -/
theorem leads_fetchInputs (lib : CoinRuntime G V) (blocks : BlockLibrary G)
    (places_ : PlaceLibrary G M) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (code : CoinCode G m) {depth : Nat} (deep : G.deep + 1192 ≤ depth)
    (deep' : C.deep + 80 ≤ depth)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] ([(r 0, 8), (r 1 + 64#64, 4)] ++ (hs ++ cs))
      (depth + 48) (fetchInputsCost G V C M B.txs.val n n'
        (t.needAll B.txs.val height).2.length))
    (able : ∀ s ∈ hs ++ cs, Able G.base S s)
    (apart : ∀ s ∈ hs ++ cs, Away s [(r 0, 8), (r 1 + 64#64, 4)]) (far : ∀ s ∈ hs, Away s cs)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (view : Shown (reads G.p) 8 (r 0, 8)) (map : readLE m (r 0) 8 = p)
    (block : BlockBoxAt G S (r 1) B) (at_ : readLE m (r 1 + 64#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (coins : BlockCoins G.base S V m p bs B.txs.val hs t n)
    (holds : C.holds S m (r 3) cs U n')
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 1 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ B.txs.val, Bounded tx) (some_ : B.txs.val ≠ [])
    (few : B.txs.val.length < 2 ^ 24) (most : inCount B.txs.val.tail < 2 ^ 24) :
    Leads G.p G.lib ⟨0x7c0fa0#64, r, g, m, fs⟩
      (Returned G ⟨0x7c0fa0#64, r, g, m, fs⟩ ([(r 4 + 8#64, 24)] ++ (hs ++ cs))
        (fetchInputsCost G V C M B.txs.val n n' (t.needAll B.txs.val height).2.length)
        fun q heap => q 0 = 0#64 ∧ q 3 = 0#64 ∧ LoadListResult G.base S V C m p (r 3) bs B.txs.val hs
          cs (needKeys B.txs.val n) n' U (t.needAll B.txs.val height) heap) := by
  have pool := ready.pool able apart (n := 56) (by omega) rfl
  have ready' := ready.known
  have fresh : ∀ s ∈ hs ++ cs, Fresh G.base m m (hs ++ cs) s := pool.fresh m
  clear ready able apart
  have whole := code
  obtain ⟨sigs, scripts, merkle, sizes, code⟩ := code
  xgo_start 48
  replace now := now.widen (hs := hs ++ cs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  have before := now
  refine leads_renew now pool.split.1 pool.split.2 far
    (leads_needAll (S := S) (hs := hs) (n := n) (height := height) (t := t) (p := p) (bs := bs)
      (B := B) lib blocks gl places_ ⟨sigs, scripts, merkle, sizes, code⟩
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ low ?_ ?_ small some_ few most) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?rest
  case rest =>
    xgo_next q mid ⟨pool, other, bytes, hs₁, room, coins, list, le, len, cap, fresh', off⟩
    generalize t.needAll B.txs.val height = x at *
    obtain ⟨poolH, farH, freshH⟩ := pool _ fresh'
    have made := list.made
    dsimp only at made
    obtain ⟨poolN, farN, -⟩ := pool [(q 0, 36 * room)] fun s mem =>
      List.mem_singleton.mp mem ▸ made.more (by simp)
    have fresh₂ : Fresh G.base m mid [] (q 0, 36 * room) :=
      made.chain (fun _ mem => nomatch mem) (before.stores (by region)).live
    have length : x.2.length < 2 ^ 31 := by omega
    xgo_run
    refine leads_callLoad (d := q 0) (room := room) (os := x.2) (t := x.1) (p := p) (bs := bs)
      (n := needKeys B.txs.val n) (n' := n') (U := U) (v := r 0) (c := r 3) lib cache gl now poolH
      other poolN farH (fun s mem t one => ?_)
      ⟨sigs, scripts, merkle, sizes, code⟩ coins (cache.same holds bytes)
      ⟨list.cells, list.keys, list.fits, list.small, fresh₂⟩ length
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep' ?_ ?_ ?_ ?_ ?_ ?_ view ?_ ?_ ?last
    case last =>
      xgo_next q' heap ⟨zero, zero', result⟩
      xgo_run
      xgo_return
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
    all_goals xgo_side
  case refine_1 =>
    refine ready_pool now pool.split.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try xgo_side
    exact Nat.le_add_right _ _
  case refine_2 => exact pool.split.1.able
  case refine_3 =>
    exact (pool.split.1.less (qs := [(r 0, 8), (r 1 + 64#64, 4)]) (by region)).away
  case refine_6 =>
    xgo_side
    simp only [readMemory]
  case refine_8 =>
    xgo_side
    simp only [readMemory]
  case refine_9 =>
    exact coins.same lib.maps (pool.split.1.same (w := [(r 4 + 18446744073709551560#64, 56),
      (r 4 + 8#64, 24)]) (by region) (by region))
  case refine_17 => exact Nat.le_add_right _ _
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
