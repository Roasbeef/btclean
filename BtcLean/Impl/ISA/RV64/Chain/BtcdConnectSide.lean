import BtcLean.Impl.ISA.RV64.Chain.BestAfter
import BtcLean.Impl.ISA.RV64.Chain.BestTactic

/-!
  # A side chain in btcd's connectBestChain

  Checked claims:
  * `leads_bestSide`: a block whose chain does not have more work leaves the best chain
    as it is.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {C : CoinView} {u q : Nat → Word}
  {m m₀ : Memory} {i v t g o f : Word} {s : BestStore} {l a : List BlockHeader}
  {W : Word → Word} {c : CoinState} {h : BlockHeader} {rs old : List (Word × Nat)}
  {cost e depth n : Nat}

/-- A run of the function to the return for a side chain. -/
abbrev BestStays (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m : Memory)
    (rs : List (Word × Nat)) (cost : Nat) (old : List (Word × Nat)) (u : Nat → Word) (i v : Word)
    (s : BestStore) (t : Word) (l : List BlockHeader) (W : Word → Word) (c : CoinState)
    (at_ : Word) (q : Nat → Word) (heap : Memory) : Prop :=
  Leads G.p G.lib ⟨at_, q, heap⟩ (Returned G ⟨btcdRV64BestConnectBase, u, m⟩ rs cost
    fun q heap => q 10 = 0#64 ∧ q 11 = 0#64 ∧ BestAfter G V C S m heap old (u 10) i v s t l W c)

set_option maxRecDepth 65536 in
/-- Both log lines of a side chain lead to the same return. -/
private theorem leads_stayReturn (parts : Linked G.p ConnectPart.image m)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m) :
    BestStays G V C S m₀ rs cost old u i v s t l W c 0x2e15bc#64 q m := by
  obtain ⟨⟨now, pool, fresh, rest, top, thread, ⟨back, chain, node, block, previous, slow⟩,
    index⟩, coins⟩ := run
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := rest
  delta bestRanges at now pool away
  unfold BestStays
  go_run
  go_return
  exact ⟨trivial, trivial, fresh, index, coins⟩

/-- A log line leads to this return. -/
private theorem leads_stayLine {k : Nat} {at_ : Word} (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (parts : Linked G.p ConnectPart.image m)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m) (cheap : k ≤ e)
    (line : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m →
      Leads G.p G.lib ⟨at_, q, m⟩ (Reached G 0x2e15bc#64 (u 2 + 18446744073709551328#64) m
        (sideRanges (u 2 + 18446744073709551328#64)) k fun _ _ => True)) :
    BestStays G V C S m₀ rs cost old u i v s t l W c at_ q m := by
  refine ((line run).frozen G.keep).bind fun t ⟨back, frozen⟩ => ?_
  dsimp only at frozen
  rv_transport frozen
  have at_ : t.pc = 0x2e15bc#64 := back.at_
  replace run := run.behind lib coins back cheap
  obtain ⟨_, q', heap⟩ := t
  subst at_
  exact leads_stayReturn parts run

set_option maxRecDepth 65536 in
/-- The chain of the block does not have more work than the best chain. -/
theorem leads_bestSide (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (parts : Linked G.p ConnectPart.image m)
    (types : BtcdTypes S) (logs : LogTypes S) (logger : InfoLogger G S 0xa87720#64 g o f)
    (deep : G.deep + 512 ≤ depth) (chain : ChainAt G S (u 11) (h :: a))
    (root : back S (u 11) a.length = back S t (l.length - 1))
    (previous : Text G S (S.data (u 12) + 4#64) h.prevBlockHash.bytes)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m)
    (cheap : 5 * G.fee ≤ e) :
    BestStays G V C S m₀ rs cost old u i v s t l W c 0x2e13c0#64 q m := by
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  delta bestRanges at away
  best_facts
  unfold BestStays
  go_run
  best_call (run.scratch lib coins (fun _ _ => rfl) ?_ ?_).fork (a := h :: a) lib coins views
    deep ?_ ?_ ?_ with q₁ heap ⟨k, fork, found⟩
  have pos : k ≠ 0 := by
    rintro rfl
    exact fork.last 1 (by decide) (Nat.succ_pos _) (List.length_pos_iff.mpr run.index.some) root
  have base := chain.drop (k := (h :: a).length - k) (Nat.sub_le _ _)
  rw [← found] at base
  obtain ⟨y, l', eq⟩ := List.exists_cons_of_ne_nil (l := (h :: a).drop ((h :: a).length - k)) (by
    have := fork.le
    rw [ne_eq, List.drop_eq_nil_iff]
    omega)
  rw [eq] at base
  have shown := base.1.shown
  have own := base.1.own
  have hash := base.1.hash
  clear pos fork found
  go_run
  best_call (run.scratch lib coins (by region) ?_ ?_).equal lib coins blocks deep y.hash
    h.prevBlockHash ?_ ?_ ?_ ?_ with q₂ heap order
  have one : readLE heap (u 2 + 18446744073709551536#64) 8 = q₁ 10 :=
    (same.read (by region)).trans (by simp only [readMemory])
  have two : readLE heap (u 2 + 18446744073709551528#64) 8 = q₁ 10 + 16#64 :=
    (same.read (by region)).trans (by simp only [readMemory])
  clear same
  go_run
  by_cases extend : y.hash = h.prevBlockHash
  · rw [ite_eq_left extend, ite_eq_right (by decide)]
    refine leads_stayLine lib coins parts (run.scratch (q' := Btcd.RiscV.put q₂ 5 (1#64 &&& 255#64))
      lib coins (fun _ _ => rfl) rfl rfl) cheap fun run => ?_
    refine leads_connectFork rt jumps parts types logs logger deep (run.line cheap) frame ?_
      run.top run.thread chain base ?_ ?_ ?_
    all_goals
      simp only [BitVec.add_assoc, addLiterals]
      with_reducible assumption
  · rw [ite_eq_right extend, ite_eq_left (by decide)]
    refine leads_stayLine lib coins parts (run.scratch (q' := Btcd.RiscV.put q₂ 5 (0#64 &&& 255#64))
      lib coins (fun _ _ => rfl) rfl rfl) cheap fun run => ?_
    refine leads_connectSide rt jumps parts types logs logger deep (run.line cheap) frame ?_
      run.top run.thread chain base ?_ ?_ ?_
    all_goals
      simp only [BitVec.add_assoc, addLiterals]
      with_reducible assumption

end BtcLean.Impl.ISA.RV64.Chain
