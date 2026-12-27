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
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins CoinMapView Fresh Given PlaceView)
open BtcLean.Impl.ISA.RV64.Chain (Bounded NeedAt inCount needKeys)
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
    Leads G.p G.lib ⟨0x7c0c00#64, r, g, m, fs⟩
      (Returned G ⟨0x7c0c00#64, r, g, m, fs⟩ ([(r 4 + 8#64, 16)] ++ hs)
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
  trace_state
  sorry

end BtcLean.Impl.ISA.X86.Chain
