import BtcLean.Impl.ISA.RV64.Chain.BtcdFetchInputs
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinBody
import BtcLean.Impl.ISA.RV64.Chain.CheckGiven
import BtcLean.Impl.ISA.RV64.Chain.CheckState

/-!
  # btcd's checkConnectBlock loads the coins for the inputs on RV64

  UNFINISHED: this file does not build and no module imports it from `BtcLean.lean`. The call of
  fetchInputUtxos and most of its conditions are done. HANDOFF.md says what is left.

  Planned claims:
  * `leads_checkFetch`: the function loads the coins and then checks the block against them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Go.Given} {V : CoinMapView} {C : CacheView} {D : DeploymentView}
  {M : PlaceView} {I : IndexView} {u : Nat → Word} {start heap : Memory}
  {ws hs cs ds new : List (Word × Nat)} {cost depth k n n' : Nat} {p c : Word} {bs : List Word}
  {b : BtcLean.Block} {l : List BlockHeader} {P : ChainParams} {g : Hash256}
  {f : List (BitVec 8) → Word} {i : Nat} {T : Hash256 → List BlockHeader} {tip : Word}
  {best : List BlockHeader} {points : List (Nat × Hash256)}
  {active : Word → List BlockHeader → Prop} {seen : List BlockHeader → Prop}
  [Decidable (active 2#64 l)] [Decidable (active 3#64 l)] [Decidable (active 4#64 l)]
  {claim : (Nat → Word) → Memory → Prop} {t : CoinTable} {q : Nat → Word}
  {deep : Nat} {price : BtcLean.Block → Nat} {U : OutPoint → Option Coin}

set_option maxRecDepth 65536 in
/-- The function loads the coins for the inputs and checks the block. -/
theorem leads_checkFetch (lib : CoinRuntime G V) (sort : SortLibrary G) (blocks : BlockLibrary G)
    (places_ : PlaceLibrary G M) (cache : CacheLibrary G C) (index : IndexLibrary G I)
    (given : CheckGiven G I S u l b P bs c g f i T tip best points)
    (states : ∀ S', Extends S S' → DeploymentStates G S' D (u 10) seen active) (here : seen l)
    (scripts_ : ∀ S', Extends S S' → ScriptStates G S' V D (u 10) deep price)
    (deep₁ : D.deep + 224 ≤ depth) (deep₂ : G.deep + 1240 ≤ depth) (deep₃ : deep ≤ depth)
    (deep₄ : C.deep + 128 ≤ depth)
    (cheap : fetchInputsCost G V C M b.txs.val n n' (t.needAll b.txs.val).length +
      joinBodyCost G V D price b (n + (t.needAll b.txs.val).length) ≤ k)
    (order : active 3#64 l → ScriptHashOn b.header) (order' : active 4#64 l → active 3#64 l)
    (small : ∀ tx ∈ b.txs.val, Bounded tx) (few : b.txs.val.length < 2 ^ 24)
    (most : inCount b.txs.val.tail < 2 ^ 24)
    (below : ∀ t', CoinTable.Loads U t (t.needAll b.txs.val) t' → t'.Below l.length)
    (short : ∀ t', CoinTable.Loads U t (t.needAll b.txs.val) t' → ∀ tx ∈ b.txs.val,
      ShortSpends t' tx)
    (free : ∀ s ∈ fastLocks S (u 10), readLE heap s.1 4 = 0#64)
    (state : CheckState G S V C D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p c bs b.txs.val
      hs cs ds (fastLocks S (u 10)) t n n' U heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread)
    (bad : ∀ q last S' N cs' t', q 10 = ruleErrorTable →
      CheckKept G S C D heap c (hs ++ cs) ds (fastLocks S (u 10)) U
        (n' + (t.needAll b.txs.val).length) S' N cs' last →
      CoinTable.Loads U t (t.needAll b.txs.val) t' →
      (¬∃ t'', JoinAccepts P (FastAddable S f T b.header.hash tip best points) active l b t' t'') →
        claim q last)
    (done : ∀ q last S' N cs' t' t'', q 10 = 0#64 →
      CheckKept G S C D heap c (hs ++ cs) ds (fastLocks S (u 10)) U
        (n' + (t.needAll b.txs.val).length) S' N cs' last →
      CoinTable.Loads U t (t.needAll b.txs.val) t' →
      JoinAccepts P (FastAddable S f T b.header.hash tip best points) active l b t' t'' →
      CheckView G V heap (u 13) p bs b.txs.val (hs ++ cs) (fastLocks S (u 10)) t'' b.header.hash S'
        N cs' last → claim q last) :
    Leads G.p G.lib ⟨0x2fc196#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  have site := given.site
  have gl := given.constants.coins
  obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
    flagsCode, indexes, views⟩, now, pool, cpool, dpool, others, far, off, apart, coins, holds,
    known⟩ := state
  obtain ⟨back, chain_, node, block, view_, none, best_, hash, map⟩ := kept
  have frame := site.frame
  have args := site.args
  have view := site.view
  have away' := site.away
  have away := site.away
  have link := site.link
  have thread' := site.thread
  have box := site.box
  have boxShown := box.shown
  have cacheShown := given.cache
  have cacheOwn := given.cache'
  have cached : readLE S.start (u 10 + 184#64) 8 = c := given.cached
  have tall := given.tall
  have height := given.height
  have some_ := site.some
  have at_bs := site.at_bs
  have before := now
  have pool' := pool
  have cpool' := cpool
  replace now := now.input tall
  replace pool := (pool.join cpool).input tall
  replace dpool := (dpool.join others).input tall
  simp only [joinWrites, joinHolds] at now pool dpool away
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  have start_ := pool.fresh heap
  go_run
  refine leads_renew now pool dpool off (leads_fetchInputs (S := S) (hs := hs) (cs := cs)
    (n := n) (n' := n') (height := l.length) (t := t) (p := p) (bs := bs) (B := b) (U := U)
    (depth := depth - 48) lib blocks places_ cache gl
    ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ (by omega) (by omega)
    ?ready pool.able ?off far ?args ?view ?map ?box ?tall ?coins ?holds ?at_bs small some_ few
    most) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?rest
  case rest =>
    go_next v last ⟨renew, others, bytes, zero, zero', result⟩
    go_run 0xd8
    simp only [↓readPut, cached] at result
    obtain ⟨N, hs', cs', es, eq, coins, holds, fresh₂, fresh₃, farC, farN⟩ := result
    dsimp only at eq coins holds
    obtain ⟨poolH, offH, -⟩ := renew _ fresh₂
    obtain ⟨-, offN, -⟩ := renew N fun s mem => (fresh₃ s mem).more fun _ mem => nomatch mem
    have lasting := fun s mem => (fresh₃ s mem).lasting before.world fun _ mem => nomatch mem
    have grow : Extends S (S.keep last N) := extends_keep now.world.still
    have pools := (poolH.join others).less (qs := joinHolds (u 2) (u 13)) (by
      simp only [joinHolds]; region)
    have living := now.live
    have first₀ := before.live
    have wide := now.world.still
    obtain ⟨now, pools, -, back'⟩ := now.own_run_more (pc := btcdRV64ConnectBlockBase) (r := u)
      ((poolH.join others).less (qs := (u 12 + 64#64, 4) :: joinHolds (u 2) (u 13))
        fun s mem => ⟨s, mem, .refl⟩) lasting (w' := joinWrites (u 2) (u 13))
      (l' := joinHolds (u 2) (u 13)) (fun s mem => ⟨s, mem, .refl⟩) joinWrites_held
      (fun s mem => ⟨s, .tail _ mem, .refl⟩) ?farW fun s mem t one => ?farP
    sorry
  case ready =>
    refine now.ready_pool pool ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
  case off =>
    exact (pool.less (qs := [(u 13, 8), (u 12 + 64#64, 4)]) (by region)).away
  case holds =>
    simp only [↓readPut]
    exact holds
  case refine_7 => omega
  case tall =>
    simp only [↓readPut]
    exact (read_agree fun x hit => still x (tall x hit)).trans height
  all_goals (try go_side)

end BtcLean.Impl.ISA.RV64.Chain
