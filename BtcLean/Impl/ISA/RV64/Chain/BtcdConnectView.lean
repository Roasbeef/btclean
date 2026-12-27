import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.BestTactic
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse

/-!
  # The new view of the coins in btcd's connectBestChain

  Checked claims:
  * `leads_emptyView`: `makemap_small` returns an empty map for a view.
  * `leads_bestView`: the function creates a view that shows the coins behind the best
    chain. Then it calls checkConnectBlock.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {C : CoinView} {A : Activation}
  {old : List (Word × Nat)} {u q r : Nat → Word} {m m' : Memory} {i v t b sp f : Word}
  {s : BestStore} {l : List BlockHeader} {W : Word → Word} {c : CoinState} {y : BlockHeader}
  {H : Hash256} {e depth k : Nat} {w x new ks : List (Word × Nat)} {post : State → Prop}

/-- `makemap_small` returns an empty map. Its ranges are new. -/
theorem leads_emptyView (coins : CoinLibrary G V C b) (now : Now G S A sp depth w x new k m)
    (pool : Pool G S A sp x ks m) (stores : Changes w m m') (link : (r 1).toNat % 2 = 0)
    (top : r 2 = sp) (thread : r 27 = G.thread) (deep : G.deep ≤ depth) (inner : Covered w x)
    (cheap : G.fee ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w x new k m' →
      Now G S A sp depth w x new (k - G.fee) heap → Still S.I S.start heap →
      Spares x [] m' heap →
      (∃ hs, Pool G S A sp x (hs ++ ks) heap ∧ (∀ s ∈ ks, Same s m heap) ∧
        (∀ s ∈ hs, Fresh G A.mem heap [] s) ∧ (∀ s ∈ hs, Away s ks) ∧ C.empty heap (q 10) hs) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x7a688#64, r, m'⟩ post := by
  have none {v : List (Word × Nat)} : Covered [] v := fun _ mem => (nomatch mem)
  refine leads_renew (rs := []) (hs := []) now .nil pool (fun _ mem => (nomatch mem))
    (coins.small S r m' (now.ready stores link top thread none none none deep cheap trivial)) stores
    top thread none none inner cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, pool, same, hs, fresh, map⟩ := out
  obtain ⟨pool', far, fresh⟩ := renew hs fresh
  exact next q heap top thread was after still spares ⟨hs, pool'.join pool, same, fresh, far, map⟩
    frozen

set_option maxRecDepth 65536 in
/-- The function creates a view and calls checkConnectBlock. -/
theorem leads_bestView (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (parts : Linked G.p ConnectPart.image m)
    (type : Constant S btcdRV64ViewpointTypeBase btcdRV64ViewpointType)
    (deep : G.deep + 512 ≤ depth)
    (previous : Text G S (S.data (u 12) + 4#64) H.bytes)
    (tip : (C.after c.chain).headers.head? = some y) (same : H = y.hash) (settled : c.ahead = none)
    (run : BestRun G V C S A old u i v s t l W c depth e q m) (cheap : 2 * G.fee ≤ e)
    (known : readLE m (bestFlag u) 8 = f) :
    Leads G.p G.lib ⟨0x2de8ca#64, q, m⟩ fun x => ∃ p hs, x.pc = 0x2f6538#64 ∧
      x.regs 10 = u 10 ∧ x.regs 11 = u 11 ∧ x.regs 12 = u 12 ∧ x.regs 13 = p ∧ x.regs 14 = 0#64 ∧
      x.regs 1 = 0x2de962#64 ∧ readLE x.mem (bestFlag u) 8 = f ∧
      BestRun G V C S A old u i v { s with coins := (p, 40) :: (hs ++ s.coins) } t l W
        { c with view := some (p, c.chain), inputs := none } depth (e - 2 * G.fee) x.regs
          x.mem := by
  obtain ⟨⟨now, pool, fresh, rest, top, thread, ⟨back, chain, node, block, place, slow⟩,
    index⟩, held⟩ := run
  have rest' := rest
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := rest
  have size : readLE S.start 0x508b00#64 8 = 40#64 := type.read 0 8 40 (by decide)
  have own : Within S.I (0x508b00#64, 48) := type.own
  have flag := rt.flag
  have source : Shown G.p.readable 1 (S.data (u 12) + 4#64, 32) := by
    simpa only [H.2] using previous.shown
  have source' : Within S.I (S.data (u 12) + 4#64, 32) := by simpa only [H.2] using previous.own
  delta bestRanges at now pool away
  delta bestFlag at known
  have still := now.world.still
  have skirts := now.skirts
  go_run
  refine leads_emptyView coins now pool ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_8 =>
    clear pool
    go_next q₁ heap ⟨hs, pool, bytes, new, apart, empty⟩
    have kept := bytes
    go_run
    have was := pool
    have able := now.able
    go_keep pool rt.newObject S _ _ 40 8 with q₂ heap ⟨fresh₁, object₁, zeros⟩
    replace pool := pool.cons_stores was able (by region) fresh₁
    have all := bytes
    go_run
    go_meet_keep pool 0x2de8fa [10, 5 ↦ q₁ 10] with q₃ heap
    replace all := same_all all bytes
    clear bytes was
    go_run 66
    go_copy final
    have writes : Changes [(q₂ 10, 40)] heap final := by region
    have wide := writes.mono (qs := (q₂ 10, 40) :: (u 2 + 18446744073709551328#64, 288) ::
      bestRanges u i v) (by simp)
    replace all := same_all all (pool.same (by region) writes)
    replace pool := pool.stores now.able wide
    replace now := now.stores wide
    replace empty := coins.empty_same empty fun r mem => all r (List.mem_append_left _ mem)
    replace kept := same_all kept fun r mem => all r (List.mem_append_right _ mem)
    have made := now.made _ (.head _)
    have far : Away (q₂ 10, 40) ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) := by
      region
    have whole : Pool G S A (u 2 + 18446744073709551328#64)
        ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v)
        ((q₂ 10, 40) :: (hs ++ s.ranges)) final :=
      Pool.join (hs := [(q₂ 10, 40)]) ⟨List.forall_mem_singleton.mpr (now.able _ (.head _)),
        List.forall_mem_singleton.mpr (now.held _ (.head _)),
        List.forall_mem_singleton.mpr (now.mine _ (.head _)), List.forall_mem_singleton.mpr far⟩
        (pool.less (by region))
    go_run
    refine .done ⟨q₂ 10, hs, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨now.less ?_ ?_ ?_ le_rfl ?_, ?_, ?_,
      rest', ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    case refine_12 =>
      refine whole.sub fun r mem => ?_
      rcases BestStore.mem_renew.mp mem with mem | mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .head _
        · exact .tail _ ((List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
            List.mem_append_right _ (BestStore.coins_sub mem))
      · exact .tail _ (List.mem_append_right _ (BestStore.others_sub mem))
    case refine_13 =>
      intro r mem
      rcases BestStore.mem_renew.mp mem with mem | mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact made.more (List.nil_subset _)
        · rcases List.mem_append.mp mem with mem | mem
          · exact ((new r mem).more (List.nil_subset _)).last
              (pool.held r (List.mem_append_left _ mem))
          · exact (fresh r (BestStore.coins_sub mem)).last
              (pool.held r (List.mem_append_right _ (BestStore.coins_sub mem)))
      · exact (fresh r (BestStore.others_sub mem)).last
          (pool.held r (List.mem_append_right _ (BestStore.others_sub mem)))
    case refine_22 =>
      refine (index.same lib (index.lock.same (by region)) (by region) (by region) ?_ kept).renew
        (fun r mem r' one => ?_) fun r mem => ?_
      · simp only [readMemory]
        exact index.free
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact (pool.away r' (List.mem_append_right _ (BestStore.others_sub one)) _
            (.head _)).symm
        · rcases List.mem_append.mp mem with mem | mem
          · exact apart r mem r' (BestStore.others_sub one)
          · exact index.far r mem r' one
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact made.off now.first fun _ mem => nomatch mem
        · rcases List.mem_append.mp mem with mem | mem
          · exact (new r mem).off now.first fun _ mem => nomatch mem
          · exact index.off r (BestStore.coins_sub mem)
    case refine_23 =>
      refine coins.view (coins.same held fun r mem => kept r (BestStore.coins_sub mem)) settled
        empty ?_ object₁ (fun z head n lt => ?_) (fun r mem => ?_) (fun r mem => ?_)
        fun r mem r' one => apart r mem r' (BestStore.coins_sub one)
      · simp only [readMemory]
      · obtain rfl : y = z := Option.some.inj (tip.symm.trans head)
        rw [y.hash.2] at lt
        have input := previous.own _ (hits_offset (by rw [H.2]; exact lt))
        refine (copy n lt).trans ((changes _ (outside_iff.mpr fun r mem hit => ?_)).symm.trans
          ((now.world.still _ input).trans ((previous.value n (by rw [H.2]; exact lt)).trans ?_)))
        · obtain rfl := List.mem_singleton.mp mem
          exact (now.able _ (.head _) _ ((show Part (q₂ 10 + 8#64, 32) (q₂ 10, 40) by region) _
            hit)).2.2 input
        · simp only [same]
      · exact away_cons (pool.away r (List.mem_append_left _ mem) _ (.head _)) away_nil
      · exact (pool.away r (List.mem_append_right _ (BestStore.coins_sub mem)) _ (.head _)).symm
    case refine_7 =>
      delta bestFlag
      simp only [readMemory]
    all_goals first | with_reducible rfl | region | omega | simp only [↓readPut, readMemory]
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
