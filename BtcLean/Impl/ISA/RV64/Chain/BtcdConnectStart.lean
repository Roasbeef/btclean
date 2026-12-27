import BtcLean.Impl.ISA.RV64.Chain.BestTactic

/-!
  # The start of btcd's connectBestChain

  Checked claims:
  * `leads_bestStart`: the function saves its arguments and compares the hash of the
    previous block with the last block of the best chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {C : CoinView} {u : Nat → Word} {m : Memory}
  {i v t : Word} {s : BestStore} {l : List BlockHeader} {W : Word → Word} {c : CoinState}
  {y : BlockHeader} {H : Hash256} {cost depth : Nat}

set_option maxRecDepth 65536 in
/-- The function compares the hash of the previous block with the tip. -/
theorem leads_bestStart (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (parts : Linked G.p ConnectPart.image m)
    (deep : G.deep + 512 ≤ depth)
    (ready : Ready G S u m (bestRanges u i v) s.ranges (depth + 288) cost)
    (able : ∀ r ∈ s.ranges, Able G S r)
    (spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24)) (site : BestSite G S (u 10) i v)
    (off : Off G (v, 32)) (index : BestIndex G V S m i v s t (y :: l) W)
    (held : C.holds S m (u 10) s.coins c) (shown : Shown G.p.readable 8 (u 12, 8))
    (own : Within S.I (u 12, 8)) (shown' : Shown G.p.readable 1 (S.data (u 12), 1))
    (previous : Text G S (S.data (u 12) + 4#64) H.bytes) (slow : u 13 &&& 1#64 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64BestConnectBase, u, m⟩ fun x =>
      BestRun G V C S ⟨u 2, bestRanges u i v ++ s.ranges, cost, m⟩ s.ranges u i v s t (y :: l) W c
        depth cost x.regs x.mem ∧
        x.pc = if H = y.hash then 0x2de89e#64 else 0x2dec5c#64 := by
  have pool := ready.pool (l := []) able (fun _ _ _ mem => (nomatch mem)) (n := 288) (by omega) rfl
  have ready' := ready.known (l := [])
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := id site
  clear ready able
  go_start 288
  replace now := now.widen (hs := s.ranges)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  refine leads_name (fun final => BestSlots S u final ∧
    Changes [(u 2 + 18446744073709551328#64, 288), (u 2 + 8#64, 24)] m final ∧
    Linked G.p BtcdJumpsRV64.image final ∧ Linked G.p BtcdViewRV64.image final ∧
    Linked G.p ConnectPart.image final) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, jumps, views, parts⟩
    fun final ⟨slots, stores, jumps, views, parts⟩ => ?_
  on_goal -1 =>
    have wide : Changes ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) m final :=
      stores.mono (by simp)
    have pool' := pool.stores now.able wide
    have bytes := pool.same (fun r mem => ⟨r, mem, .refl⟩) wide
    have node := index.view.chain.1
    have run : BestRun G V C S ⟨u 2, bestRanges u i v ++ s.ranges, cost, m⟩ s.ranges u i v s t
        (y :: l) W c depth cost (Btcd.RiscV.put u 2
          (u 2 + 18446744073709551328#64)) final :=
      ⟨⟨(now.stores wide).less ?_ ?_ ?_ le_rfl le_rfl, pool', fun r mem => pool'.fresh _ r mem,
        ⟨link, thread, site, off, frame, spill, away, by region, by region, by region⟩, rfl, thread,
        slots, index.same lib (index.lock.same ?_) ?_ ?_ ?_ bytes⟩,
        coins.same held fun r mem => bytes r (.tail _
          (List.mem_append_right _ (List.mem_append_right _ mem)))⟩
    · have shown₁ := node.shown
      have own₁ := node.own
      have hash := node.hash
      clear pool' bytes wide now pool ready'
      best_facts
      best_call (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).tip lib coins views deep
        ?_ ?_ with q₁ heap place
      go_run
      best_call (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).equal lib coins blocks deep H y.hash
        ?_ ?_ ?_ ?_ with q₂ heap order
      go_run
      by_cases top : H = y.hash
      · rw [ite_eq_left top, ite_eq_right (by decide), ite_eq_left top]
        exact .done ⟨run.scratch lib coins (fun _ _ => rfl) rfl rfl, rfl⟩
      · rw [ite_eq_right top, ite_eq_left (by decide), ite_eq_right top]
        go_run
        exact .done ⟨run.scratch lib coins (fun _ _ => rfl) rfl rfl, rfl⟩
    all_goals first | region | (simp only [readMemory]; exact index.free)
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory, slow]
    decide
  · region

end BtcLean.Impl.ISA.RV64.Chain
