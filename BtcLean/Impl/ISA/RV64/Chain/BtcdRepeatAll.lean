import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdRepeatLoad

/-!
  # Repeated transactions in btcd on RV64

  btcd checks the rule of BIP30 in `checkBIP0030`: no output of a block may replace a coin that is
  not spent.

  Checked claims:
  * `leads_repeatAll`: `checkBIP0030` returns no error exactly when no coin has the outpoint of an
    output of the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {r : Nat → Word} {m : Memory}
  {n n' depth : Nat} {p c : Word} {hs cs : List (Word × Nat)} {bs : List Word} {B : BtcLean.Block}
  {t : CoinTable} {U : OutPoint → Option Coin}

/-- The check takes at most this much from the heap. -/
def repeatCost (G : Program) (V : CoinMapView) (C : CacheView) (t : CoinTable) (txs : List Tx)
    (n n' : Nat) : Nat :=
  5 * G.fee + 72 * txs.length + repeatEachCost G (createdBy txs).length txs +
    fetchCoinsCost G V C t (createdBy txs) n n'

set_option maxRecDepth 65536 in
/-- The BlockChain is at X10, the btcutil.Block is at X12, and the view is at X13. -/
theorem leads_repeatAll (lib : CoinRuntime G V) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (code : ConnectCode G.p m) (deep : G.deep + 240 ≤ depth) (deep' : C.deep + 240 ≤ depth)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] ([(r 13, 8), (r 10 + 184#64, 8)] ++ (hs ++ cs))
      (depth + 320) (repeatCost G V C t B.txs.val n n'))
    (able : ∀ s ∈ hs ++ cs, Able G S s)
    (apart : ∀ s ∈ hs ++ cs, Away s [(r 13, 8), (r 10 + 184#64, 8)])
    (far : ∀ s ∈ hs, Away s cs)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32))
    (view : Shown G.p.readable 8 (r 13, 8)) (map : readLE m (r 13) 8 = p)
    (chain : Shown G.p.readable 8 (r 10 + 184#64, 8)) (cached : readLE m (r 10 + 184#64) 8 = c)
    (block : BlockBoxAt G S (r 12) B) (coins : BlockCoins G S V m p bs B.txs.val hs t n)
    (holds : C.holds S m c cs U n')
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 12 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (small : ∀ tx ∈ B.txs.val, Bounded tx) (few : B.txs.val.length < 2 ^ 24)
    (most : (createdBy B.txs.val).length < 2 ^ 24) (some_ : createdBy B.txs.val ≠ []) :
    Leads G.p G.lib ⟨btcdRV64ConnectNoRepeatsBase, r, m⟩
      (Returned G ⟨btcdRV64ConnectNoRepeatsBase, r, m⟩ ([(r 2 + 8#64, 32)] ++ (hs ++ cs))
        (repeatCost G V C t B.txs.val n n') fun q heap =>
          Verdict (∀ o ∈ createdBy B.txs.val, t.shown U o = none) (q 10) ∧
            LoadListResult G S V C m p c bs B.txs.val hs cs n n' U
              (t, t.missing (createdBy B.txs.val)) heap) := by
  have pool := ready.pool able apart (n := 320) (by omega) rfl
  have ready' := ready.known
  have own : Within S.I (0x51b7e0#64, 48) := gl.outPoint.own
  have size : readLE S.start 0x51b7e0#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  have enough : 5 * G.fee + 72 * B.txs.val.length ≤ repeatCost G V C t B.txs.val n n' := by
    unfold repeatCost
    omega
  have rows := block.txs
  clear ready able apart
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := code
  go_start 320
  replace now := now.widen (hs := hs ++ cs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have away' : Separate (repeatWrites (r 2)) [(r 13, 8), (r 10 + 184#64, 8)] := by
    refine ⟨?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append] <;> region
  have beyond : ∀ last s, Fresh G m last [] s → Away s (repeatHolds (r 2) (r 13) (r 10)) :=
    fun last s new => now.away new (fun s mem => ⟨s, mem, .refl⟩) fun _ mem => nomatch mem
  go_run
  go_keep pool leads_blockTransactions (b := B) with q heap ⟨list, count, cap, room, fit, high⟩
  have same := bytes
  clear bytes
  go_run
  have was := pool
  have able := now.able
  have living := fun mid (stores : Changes (repeatWrites (r 2)) heap mid) =>
    (now.stores stores).live
  dsimp only at living
  go_keep pool lib.rt.makeSlice S _ _ 36 0 B.txs.val.length 4 with q' heap' ⟨made, cells, -⟩
  replace same := same_all same bytes
  replace pool := pool.cons_stores was able (by region) made
  have made' : Fresh G m heap' [] (q' 10, 36 * B.txs.val.length) :=
    made.chain (fun _ mem => nomatch mem) (living _ (by region))
  have spot := beyond _ _ made'
  clear was able bytes made
  go_run
  go_keep pool leads_blockTransactions (b := B) with v next ⟨list', count', -⟩
  replace same := same_all same bytes
  go_run 0x74
  refine leads_name (fun last => ConnectCode G.p last ∧
    Changes [(r 2 + 18446744073709551296#64, 320)] next last ∧
    RepeatKept r B.txs.val.length p c last) ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity,
      code⟩, connect⟩, by region, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ ?_
  case refine_7 =>
    clear jumps reads sigs scripts merkle sizes sanity code connect
    intro last ⟨code, stores, kept⟩
    obtain ⟨now, all⟩ := now.unpick pool spot
    have kept_ := all.same (w := [(r 2 + 18446744073709551296#64, 320)]) (by region) stores
    obtain ⟨now, all⟩ := now.commit all (stores.mono (by simp))
    replace same := fun s mem => same_trans (same s mem) (kept_ s (.tail _ mem))
    have clear := fun s mem => pool.away s mem _ (.head _)
    refine leads_repeatEach (u := r) (a := S.data (r 12 + 72#64))
      (N := (createdBy B.txs.val).length) (hs₀ := hs) (cs := cs) (t := t) (n := n) (m := m) (p := p)
      (c := c) (k := fetchCoinsCost G V C t (createdBy B.txs.val) n n' + 4 * G.fee) lib gl rows
      at_bs small (by omega) most deep frame away' B.txs.val.length 0 _ last hs [] [] (q' 10)
      B.txs.val.length (Nat.zero_add _) (by simp)
      ⟨code, now.less ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ kept
      ⟨cells, (fun i lt => nomatch lt), Nat.zero_le _, by omega, made'.last (all.held _ (.head _))⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      fun q heap hs' new d room l eq state kept array len data head => ?_
    case refine_22 =>
      rw [List.drop_zero, List.nil_append] at eq
      subst eq
      exact leads_repeatLoad lib cache gl (by omega) (by omega) le_rfl frame args view chain away'
        link thread holds most some_ state kept array len data head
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
        List.mem_singleton.mp one ▸ clear s (List.mem_append_left _ mem)
    · exact fun s mem t one => List.mem_singleton.mp one ▸ clear s (List.mem_append_right _ mem)
    · exact coins.same lib.maps fun s mem => same s (List.mem_append_left _ mem)
    · exact fun s mem => same s (List.mem_append_right _ mem)
    · exact (all.sub (ks := hs) fun s mem => .tail _ (List.mem_append_left _ mem)).fresh m
    all_goals simp only [↓readPut, List.length_nil, Nat.mul_zero, BitVec.add_zero]
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
