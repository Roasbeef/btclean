import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedAll
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.BtcdNeedEach
import BtcLean.Impl.ISA.X86.Chain.BtcdNeedMake
import BtcLean.Impl.ISA.X86.Chain.BtcdTxMap

/-!
  # The coins that btcd needs for a block on x86-64

  Checked claims:
  * `leads_needAll`: `findInputsToFetch` puts outputs of the block into the view and returns the
    outpoints to load from the cache.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins CoinMapView Fresh Given PlaceView same_trans)
open BtcLean.Impl.ISA.RV64.Chain (Bounded NeedAt inCount needKeys zeros_of_words)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {M : PlaceView} {r : Nat → Word} {m : Memory}
  {n height : Nat} {p : Word} {hs : List (Word × Nat)} {bs : List Word} {B : BtcLean.Block}
  {t : CoinTable}
  {g : Flags} {fs : Word}

/-- The search takes at most this much from the heap. -/
def needAllCost (G : Program) (V : CoinMapView) (M : PlaceView) (txs : List Tx) (n : Nat) : Nat :=
  2 * G.fee + 72 * txs.length + placesCost G M txs.length txs +
    inCount txs.tail * needCost G V txs (needKeys txs n) (inCount txs.tail)

/-- The result of the search. The view has the coins `x.1`, and the array at `q 0` has the
outpoints `x.2`. -/
def NeedAllResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (n : Nat)
    (x : CoinTable × List OutPoint) (q : Nat → Word) (heap : Memory) : Prop :=
  ∃ hs' room, BlockCoins G.base S V heap p bs txs hs' x.1 (needKeys txs n) ∧
    NeedAt G.base ⟨0#64, [], 0, m⟩ (q 0) room x.2 heap ∧ x.2.length ≤ inCount txs.tail ∧
    q 3 = BitVec.ofNat 64 x.2.length ∧ q 1 = BitVec.ofNat 64 room ∧
    (∀ s ∈ hs', Fresh G.base m heap hs s) ∧ ∀ s ∈ hs', Away s [(q 0, 36 * room)]

set_option maxRecDepth 65536 in
/-- The view is at RAX and the btcutil.Block is at RBX. -/
theorem leads_needAll (lib : CoinRuntime G V) (blocks : BlockLibrary G)
    (gl : CoinInputs G S) (places_ : PlaceLibrary G M) (code : CoinCode G m)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] ([(r 0, 8), (r 3 + 64#64, 4)] ++ hs)
      (G.deep + 1240) (needAllCost G V M B.txs.val n))
    (able : ∀ s ∈ hs, Able G.base S s)
    (apart : ∀ s ∈ hs, Away s [(r 4, 8), (r 0, 8), (r 3 + 64#64, 4)])
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (view : Shown (reads G.p) 8 (r 0, 8)) (map : readLE m (r 0) 8 = p)
    (block : BlockBoxAt G S (r 3) B) (at_ : readLE m (r 3 + 64#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (coins : BlockCoins G.base S V m p bs B.txs.val hs t n)
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ B.txs.val, Bounded tx) (some_ : B.txs.val ≠ [])
    (few : B.txs.val.length < 2 ^ 24) (most : inCount B.txs.val.tail < 2 ^ 24) :
    Leads G.p G.lib ⟨0x7c8060#64, r, g, m, fs⟩
      (Returned G ⟨0x7c8060#64, r, g, m, fs⟩ ([(r 4 + 8#64, 16)] ++ hs)
        (needAllCost G V M B.txs.val n)
        (NeedAllResult G S V m p bs B.txs.val hs n (t.needAll B.txs.val height))) := by
  have pool := ready.pool able apart (n := 608) (by omega) rfl
  have ready' := ready.known
  have fresh : ∀ s ∈ hs, Fresh G.base m m hs s := pool.fresh m
  have shown : Shown (reads G.p) 8 _ := block.shown
  have rows := block.txs
  have enough : G.fee ≤ needAllCost G V M B.txs.val n := by
    unfold needAllCost
    omega
  clear ready able apart
  obtain ⟨sigs, scripts, merkle, sizes, code⟩ := code
  xgo_start 600
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  xgo_keep pool blocks.rand S _ _ _ _ with q heap _
  have bytes₁ := bytes
  xgo_run
  xgo_keep pool leads_blockTransactions (b := B) with q' heap' ⟨list, count, cap, room, fit, high⟩
  have bytes₂ := bytes
  xgo_run 268
  refine leads_name (fun last => CoinCode G last ∧
    Changes [(r 4 + 18446744073709551008#64, 608), (r 4 + 8#64, 16)] heap' last ∧
    NeedKept r (r 0) (r 3) (S.data (r 3 + 72#64)) height B.txs.val.length cap p last ∧
    M.holds last (r 4 + 18446744073709551560#64) [(r 4 + 18446744073709551560#64, 48),
      (r 4 + 18446744073709551192#64, 328)] (fun _ => none) 0 ∧
    readLE last (r 4) 8 = readLE m (r 4) 8 ∧
    readLE last (r 4 + 18446744073709551608#64) 8 = r 5)
    ⟨⟨sigs, scripts, merkle, sizes, code⟩, by region, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?empty, ?_,
      ?_⟩ ?onward
  case empty =>
    refine places_.empty (by region) ?_ ?_ ?_ ?_ ?_
    · simp only [readMemory]
    · simp only [BitVec.add_assoc, addLiterals, readMemory]
    · refine zeros_of_words (n := 3) rfl fun i lt => ?_
      interval_cases i <;>
        simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]
    · simp only [readMemory]
    · refine zeros_of_words (n := 40) rfl fun i lt => ?_
      interval_cases i <;>
        simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, BitVec.add_zero, readMemory]
  case onward =>
    clear sigs scripts merkle sizes code
    intro last ⟨code, stores, kept, empty, back, saved⟩
    have same := pool.same (by region) stores
    replace now := now.stores (stores.mono (by simp))
    replace pool := pool.stores now.able (stores.mono (by simp))
    replace same := fun s mem => same_trans (same_trans (bytes₁ s mem) (bytes₂ s mem)) (same s mem)
    replace now := now.less (d := G.deep + 632) (k' := inCount B.txs.val.tail * needCost G V
      B.txs.val (needKeys B.txs.val n) (inCount B.txs.val.tail) + (G.fee + 72 * B.txs.val.length) +
        placesCost G M B.txs.val.length B.txs.val)
      (w' := (r 4 + 18446744073709551192#64, 328) :: (r 4 + 18446744073709551560#64, 48) ::
        needWrites (r 4))
      (l' := (r 4 + 18446744073709551192#64, 328) :: (r 4 + 18446744073709551560#64, 48) ::
        needHolds (r 4) (r 0) (r 3)) (by region) (by region) (n' := []) (by region) (by omega)
        (by unfold needAllCost; omega)
    have far : ∀ s ∈ hs, Away s [(r 4 + 18446744073709551560#64, 48),
        (r 4 + 18446744073709551192#64, 328)] := fun s mem =>
      ((pool.less (qs := [(r 4 + 18446744073709551560#64, 48),
        (r 4 + 18446744073709551192#64, 328)]) (by region)).away s mem)
    replace pool := pool.less (qs := needHolds (r 4) (r 0) (r 3)) (by region)
    obtain ⟨now₁, mine₁⟩ := now.unpick .nil (by region)
    obtain ⟨now₂, mine₂⟩ := now₁.unpick mine₁ (by region)
    have pos : 0 < B.txs.val.length := List.length_pos_of_ne_nil some_
    refine leads_needPlaces (hs₀ := hs) (depth := G.deep + 632) (D := G.deep + 1240) lib places_ gl
      rows at_bs (fun tx mem => (small tx mem).1) (by omega) (by omega) ready' (by omega)
      B.txs.val.length 0 _ _ last hs _ [] (fun _ => none) (Nat.zero_add _)
      ⟨code, now₂, pool, mine₂, .nil, by simpa using far, fun _ _ => away_nil,
        coins.same lib.maps same, ⟨_, empty, fun _ => rfl⟩,
        fun s mem => (fresh s mem).last (pool.held s mem)⟩ (by xgo_midway) kept ?_ ?_ ?_ ?_
      fun q g heap hs₁ ms₁ new₁ state mid kept at3 => ?loops
    case loops =>
      refine leads_needMake (cap := cap) lib gl places_ pos few le_rfl ready' (by omega) mid state
        kept fit high at3 fun q g heap new₂ d state mid kept list most' place regs => ?_
      rw [← Nat.zero_add (inCount B.txs.val.tail * needCost G V _ _ _)] at state
      refine leads_needEach (hs₀ := hs) (N := needKeys B.txs.val n) (L := inCount B.txs.val.tail)
        lib gl places_ rows at_bs small (by omega) low le_rfl ready' (by omega) args view shown most
        (B.txs.val.length - 1) 0 _ _ heap hs₁ new₂ d _ n t [] (by omega) state mid kept list most'
        place le_rfl (by simp) regs
        fun q g heap hs₂ new₃ d room x eq state mid kept list le at0 at2 at9 => ?_
      obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, -, other, far, -, coins, -,
        fresh⟩ := state
      clear back saved
      delta needWrites needHolds at *
      xgo_resume 600
      xgo_run
      xgo_return
      replace eq : x = t.needAll B.txs.val height := eq
      rw [List.length_nil, Nat.zero_add] at le
      rw [← eq]
      refine ⟨hs₂, room, coins, ?_, le, ?_, ?_, fresh, fun s mem => ?_⟩ <;>
        simp only [↓readPut]
      · exact ⟨list.cells, list.keys, list.fits, list.small, list.made⟩
      · exact fun t one => far s mem t (List.mem_append_right _ one)
    all_goals simp only [↓readPut]
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
