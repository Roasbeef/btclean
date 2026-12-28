import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.BtcdRepeatLoad
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls

/-!
  # Repeated transactions in btcd on x86-64

  btcd checks the rule of BIP30 in `checkBIP0030`: no output of a block may replace a coin that is
  not spent.

  Checked claims:
  * `leads_repeatAll`: `checkBIP0030` returns no error exactly when no coin has the outpoint of an
    output of the block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins CacheView CoinMapView Fresh Given same_all
  same_trans)
open BtcLean.Impl.ISA.RV64.Chain (Bounded LoadListResult)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {r : Nat → Word} {m : Memory}
  {n n' depth : Nat} {p c : Word} {hs cs : List (Word × Nat)} {bs : List Word} {B : BtcLean.Block}
  {t : CoinTable} {U : OutPoint → Option Coin} {g : Flags} {fs : Word}

/-- The check takes at most this much from the heap. -/
def repeatCost (G : Program) (V : CoinMapView) (C : CacheView) (t : CoinTable) (txs : List Tx)
    (n n' : Nat) : Nat :=
  5 * G.fee + 72 * txs.length + repeatEachCost G (createdBy txs).length txs +
    fetchCoinsCost G V C t (createdBy txs) n n'

set_option maxRecDepth 65536 in
/-- The BlockChain is in RAX, the btcutil.Block is in RCX, and the view is in RDI. -/
theorem leads_repeatAll (lib : CoinRuntime G V) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (code : ConnectCode G m) (deep : G.deep + 248 ≤ depth) (deep' : C.deep + 248 ≤ depth)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] ([(r 7, 8), (r 0 + 184#64, 8)] ++ (hs ++ cs))
      (depth + 328) (repeatCost G V C t B.txs.val n n'))
    (able : ∀ s ∈ hs ++ cs, Able G.base S s)
    (apart : ∀ s ∈ hs ++ cs, Away s [(r 4, 8), (r 7, 8), (r 0 + 184#64, 8)])
    (far : ∀ s ∈ hs, Away s cs)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32))
    (view : Shown (reads G.p) 8 (r 7, 8)) (map : readLE m (r 7) 8 = p)
    (chain : Shown (reads G.p) 8 (r 0 + 184#64, 8)) (cached : readLE m (r 0 + 184#64) 8 = c)
    (block : BlockBoxAt G S (r 1) B) (coins : BlockCoins G.base S V m p bs B.txs.val hs t n)
    (holds : C.holds S m c cs U n')
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 1 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ B.txs.val, Bounded tx) (few : B.txs.val.length < 2 ^ 24)
    (most : (createdBy B.txs.val).length < 2 ^ 24) (some_ : createdBy B.txs.val ≠ []) :
    Leads G.p G.lib ⟨btcdAMD64ConnectNoRepeatsBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64ConnectNoRepeatsBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 32)] ++ (hs ++ cs)) (repeatCost G V C t B.txs.val n n') fun q heap =>
          Verdict (∀ o ∈ createdBy B.txs.val, t.shown U o = none) (q 0) ∧
            LoadListResult G.base S V C m p c bs B.txs.val hs cs n n' U
              (t, t.missing (createdBy B.txs.val)) heap) := by
  have pool := ready.pool able apart (n := 328) (by omega) rfl
  have ready' := ready.known
  have own : Within S.I (0xa4fee0#64, 48) := gl.outPoint.own
  have size : readLE S.start 0xa4fee0#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  have enough : 5 * G.fee + 72 * B.txs.val.length ≤ repeatCost G V C t B.txs.val n n' := by
    unfold repeatCost
    omega
  have rows := block.txs
  clear ready able apart
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
  xgo_start 320
  replace now := now.widen (hs := hs ++ cs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have beyond : ∀ last s, Fresh G.base m last [] s → Away s (repeatHolds (r 4) (r 7) (r 0)) :=
    fun last s new => now.away new (fun s mem => ⟨s, mem, .refl⟩) fun _ mem => nomatch mem
  xgo_run
  xgo_keep pool leads_blockTransactions (b := B) with q heap ⟨list, count, cap, room, fit, high⟩
  have same := bytes
  clear bytes
  xgo_run
  have was := pool
  have able := now.able
  have living := fun mid (stores : Changes (repeatWrites (r 4)) heap mid) =>
    (now.stores stores).live
  dsimp only at living
  delta repeatWrites at living
  xgo_keep pool lib.rt.makeSlice S _ _ _ _ 36 0 B.txs.val.length 4 with q' heap' ⟨made, cells, -⟩
  replace same := same_all same bytes
  replace pool := pool.cons_stores was able (by region) made
  have made' : Fresh G.base m heap' [] (q' 0, 36 * B.txs.val.length) :=
    made.chain (fun _ mem => nomatch mem) (living _ (by region))
  have spot := beyond _ _ made'
  replace cells : Owned (reads G.p) (writes G.p) 4 _ := cells
  clear was able bytes made
  xgo_run
  xgo_keep pool leads_blockTransactions (b := B) with v next ⟨list', count', -⟩
  replace same := same_all same bytes
  xgo_run 178
  refine leads_name (fun last => ConnectCode G last ∧
    Changes [(r 4 + 18446744073709551288#64, 328)] next last ∧
    RepeatKept r p c last ∧
    readLE last (r 4 + 18446744073709551512#64) 8 = BitVec.ofNat 64 B.txs.val.length ∧
    readLE last (r 4 + 18446744073709551536#64) 8 = S.data (r 1 + 72#64) ∧
    readLE last (r 4) 8 = readLE m (r 4) 8 ∧
    readLE last (r 4 + 18446744073709551608#64) 8 = r 5)
    ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, by region, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
      ?_, ?_⟩ ?loop
  case loop =>
    clear sigs scripts merkle sizes code connect
    intro last ⟨code, stores, kept, size_, list_, back, saved⟩
    obtain ⟨now, all⟩ := now.unpick pool spot
    have kept_ := all.same (w := [(r 4 + 18446744073709551288#64, 328)]) (by region) stores
    obtain ⟨now, all⟩ := now.commit all (stores.mono (by simp))
    replace same := fun s mem => same_trans (same s mem) (kept_ s (.tail _ mem))
    have clear' := fun s mem => pool.away s mem _ (.head _)
    refine leads_repeatEach (u := r) (a := S.data (r 1 + 72#64))
      (N := (createdBy B.txs.val).length) (hs₀ := hs) (cs := cs) (t := t) (n := n) (m₀ := m)
      (p := p) (c := c) (k := fetchCoinsCost G V C t (createdBy B.txs.val) n n' + 4 * G.fee) lib
      gl rows at_bs small (by omega) most deep ready' (by omega) B.txs.val.length 0 _ _ last hs []
      [] (q' 0) B.txs.val.length (Nat.zero_add _) (by simp) ?mid
      ⟨code, now.less ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ kept
      ⟨cells, (fun i lt => nomatch lt), Nat.zero_le _, by omega, made'.last (all.held _ (.head _))⟩
      size_ list_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      fun q g heap hs' new d room l eq state mid kept array len data at2 at6 at7 => ?after
    case mid => xgo_midway
    case after =>
      rw [List.drop_zero, List.nil_append] at eq
      subst eq
      exact leads_repeatLoad lib cache gl (by omega) deep' le_rfl ready' (by omega) args view
        chain holds most some_ mid state kept array len data at2 at6 at7
    · region
    · region
    · exact fun _ mem => nomatch mem
    · exact le_rfl
    · rw [List.drop_zero]
      unfold repeatCost
      omega
    · exact all.sub fun s mem => .tail _ (List.mem_append_left _ mem)
    · exact all.sub fun s mem => .tail _ (List.mem_append_right _ mem)
    · exact all.sub fun s mem => List.mem_singleton.mp mem ▸ .head _
    · exact fun s mem t one => (List.mem_append.mp one).elim (far s mem t) fun one =>
        List.mem_singleton.mp one ▸ clear' s (List.mem_append_left _ mem)
    · exact fun s mem t one => List.mem_singleton.mp one ▸ clear' s (List.mem_append_right _ mem)
    · exact coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem)
    · exact fun s mem => same s (List.mem_append_right _ mem)
    · exact (all.sub (ks := hs) fun s mem => .tail _ (List.mem_append_left _ mem)).fresh m
    all_goals simp only [↓readPut, List.length_nil]
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
