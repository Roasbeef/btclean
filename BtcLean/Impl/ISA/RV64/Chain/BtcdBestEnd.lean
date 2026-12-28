import BtcLean.Impl.ISA.RV64.Chain.BestRun
import BtcLean.Impl.ISA.RV64.Chain.ConnectParts
import BtcLean.Impl.ISA.RV64.Chain.HoldFlush
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic

/-!
  # The end of btcd's connectBestChain for another best chain

  The function saves the block index, also if `reorganizeChain` has returned an error.

  Checked claims:
  * `BestRun.hold`: the function holds the state of the best chain.
  * `leads_bestEnd`: the function saves the index and returns the error of `reorganizeChain`. The
    first result says whether there is none.

  Unfinished: when `reorganizeChain` fails, the function now calls
  `resetBestHeaderIfInvalid`, and the proof does not follow this call yet.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {A : Activation}
  {rs old kept : List (Word × Nat)} {u q : Nat → Word} {i v t g : Word} {s : BestStore}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState} {depth e cost : Nat}
  {m m₀ base : Memory}

/-- The places of the function that has started with the registers `u`. -/
abbrev bestSite (A : Activation) (old kept : List (Word × Nat)) (base : Memory) (u : Nat → Word)
    (i v : Word) : HoldSite :=
  ⟨A, old, kept, base, u 10, i, v, u 2 + 18446744073709551328#64⟩

/-- The ranges that the function writes itself. -/
abbrev bestFrame (u : Nat → Word) : List (Word × Nat) :=
  [(u 2 + 18446744073709551328#64, 288), (u 2 + 8#64, 24)]

/-- The same ranges in another order. -/
private theorem frame_order {x : Word × Nat} {b : Word} :
    Covered (holdRanges i v [x, (b + 8#64, 24)] ++ [])
      (x :: [(b + 8#64, 24), (i + 24#64, 24), (i + 56#64, 8), (v, 32)]) := by
  rw [List.append_nil]
  refine fun r mem => ⟨r, ?_, .refl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

/-- The function holds the state of the best chain. -/
theorem BestRun.hold (run : BestRun G V C S A old u i v s t l W c depth e q m) :
    HoldRun G V C S (bestSite A old [] m u i v) (bestFrame u) [] s t l W c depth e q m := by
  obtain ⟨⟨now, pool, fresh, rest, top, thread, slots, index⟩, coins⟩ := run
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := rest
  refine ⟨⟨now.less (fun r mem => frame_order r (List.mem_append_left _ mem)) frame_order
    (fun _ mem => nomatch mem) le_rfl le_rfl, pool.less frame_order, fresh, site, off, ?_,
      (fun _ mem => nomatch mem), (fun _ mem => nomatch mem), top, thread, index⟩, coins⟩
  exact .cons (List.forall_mem_cons.mpr ⟨away₂ _ (.head _), List.forall_mem_cons.mpr
      ⟨away₂ _ (.tail _ (.head _)), List.forall_mem_cons.mpr ⟨(away _ (.tail _ (.head _))).symm,
        List.forall_mem_singleton.mpr (away₁ _ (.head _)).symm⟩⟩⟩)
    (.cons (List.forall_mem_cons.mpr ⟨away₃ _ (.head _), List.forall_mem_cons.mpr
        ⟨(away _ (.tail _ (.tail _ (.head _)))).symm, List.forall_mem_singleton.mpr
          (away₁ _ (.tail _ (.head _))).symm⟩⟩)
      (.cons (List.forall_mem_cons.mpr ⟨(away _ (.tail _ (.tail _ (.tail _ (.head _))))).symm,
          List.forall_mem_singleton.mpr (away₁ _ (.tail _ (.tail _ (.head _)))).symm⟩)
        (.cons (List.forall_mem_singleton.mpr (away _ (.head _))) (List.pairwise_singleton _ _))))

set_option maxRecDepth 65536 in
/-- The function saves the index and returns the error in X10. -/
theorem leads_bestEnd (rt : Runtime G) (lib : IndexLibrary G V) (db : Database G V S i g)
    (works : ¬V.fails) (type : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (code : Linked G.p BtcdIndexRV64.image m) (parts : Linked G.p ConnectPart.image m)
    (deep : G.deep + 512 ≤ depth) (rest : BestRest G S u i v)
    (back : readLE m (u 2 + 18446744073709551328#64) 8 = u 1)
    (chain : readLE m (u 2 + 8#64) 8 = u 10)
    (run : HoldState G V S (bestSite ⟨u 2, rs, cost, m₀⟩ old kept base u i v) (bestFrame u) [] s t
      l W depth e q m) (cheap : 3 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2e1660#64, q, m⟩ (Returned G ⟨btcdRV64BestConnectBase, u, m₀⟩ rs cost
      fun q' heap => q' 10 = (if q 10 = 0#64 then 1#64 else 0#64) ∧ q' 11 = q 10 ∧ q' 12 = q 11 ∧
        (∀ r ∈ s.coins, Same r m heap) ∧ ∃ hs,
          (∀ r ∈ BestStore.ranges { s with marks := hs, dirty := ∅ }, Fresh G m₀ heap old r) ∧
          BestIndex G V S heap i v { s with marks := hs, dirty := ∅ } t l W) := by
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have thread := run.thread
  hold_facts
  go_run
  have cash : ∀ r ∈ s.coins, Same r m (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m
      (u 2 + 18446744073709551424#64) (q 10)) (u 2 + 18446744073709551544#64) (q 11)) :=
    fun r mem => run.pool.same (w := bestFrame u) (fun u one => ⟨u, List.mem_append_left _
      (.tail _ (.tail _ (.tail _ one))), .refl⟩) (by hold_stores) r (BestStore.coins_sub mem)
  hold_call (run.scratch lib ?_ ?_ ?_).flush rt lib db works type jumps locks code ?_ ?_ deep ?_ ?_
    cheap with [hs, q₁, heap] ⟨zero, same⟩
  go_run
  go_run
  obtain ⟨now, pool, fresh, site, off, apart, clear, quiet, top, thread, index⟩ := run
  go_return
  refine ⟨?_, trivial, trivial, same_all cash same, hs, fresh, index⟩
  have zero : (q 10).toNat < 1 ↔ q 10 = 0#64 := by rw [← BitVec.toNat_inj, BitVec.toNat_zero]; omega
  simp only [zero]

end BtcLean.Impl.ISA.RV64.Chain
