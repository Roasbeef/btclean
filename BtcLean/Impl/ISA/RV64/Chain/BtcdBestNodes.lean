import BtcLean.Impl.ISA.RV64.Chain.BtcdBestEnd
import BtcLean.Impl.ISA.RV64.Chain.BtcdBestLog
import BtcLean.Impl.ISA.RV64.Chain.HoldLine
import BtcLean.Impl.ISA.RV64.Chain.HoldNodes

/-!
  # btcd's connectBestChain looks for the blocks of another best chain

  Checked claims:
  * `leads_bestNodes`: the function calls `getReorganizeNodes`, writes a log line, and calls
    `reorganizeChain` with the two lists.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given}
  {rs old : List (Word × Nat)} {u q : Nat → Word} {i v t g o f : Word} {s : BestStore}
  {l a : List BlockHeader} {W : Word → Word} {c : CoinState} {depth e j cost : Nat}
  {m m₀ : Memory}

/-- The cost of the nodes and of the log line. -/
def bestNodesCost (G : Program) (V : IndexView) (d k n : Nat) : Nat :=
  nodesCost G V d n k + 3 * G.fee

/-- The function can write the area for the arguments of its callees. -/
theorem bestArgs : Covered [holdArgs (u 2 + 18446744073709551328#64)] (bestFrame u) :=
  List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩

set_option maxRecDepth 65536 in
/-- The function calls reorganizeChain with the lists of getReorganizeNodes. -/
theorem leads_bestNodes (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (type : Constant S btcdRV64ListTypeBase btcdRV64ListType)
    (elem : Constant S btcdRV64ElementTypeBase btcdRV64ElementType) (types : BtcdTypes S)
    (logs : LogTypes S) (logger : InfoLogger G S 0xa77560#64 g o f)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (locks : Linked G.p BtcdLockRV64.image m) (index : Linked G.p BtcdIndexRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (parts : Linked G.p ConnectPart.image m)
    (deep : G.deep + 512 ≤ depth) (chain : ChainAt G S (u 11) a)
    (fork : ForkAt S (u 11) a t l j) (pos : 0 < j) (two : 2 ≤ a.length)
    (status : ∀ i < a.length, (back S (u 11) i + 112#64, 1) ∈ s.status)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m)
    (cheap : bestNodesCost G V s.dirty.card (l.length - j) (a.length - j) ≤ e) :
    Leads G.p G.lib ⟨0x2dee82#64, q, m⟩ fun x => ∃ D L ds ls vs ws K hs W' base,
      (x.pc = 0x2dd7b8#64 ∧ x.regs 1 = 0x2def0c#64 ∧ x.regs 10 = u 10 ∧ x.regs 11 = D ∧
        x.regs 12 = L) ∧
      (readLE x.mem (u 2 + 18446744073709551328#64) 8 = u 1 ∧
        readLE x.mem (u 2 + 8#64) 8 = u 10) ∧ SwitchLists G x.mem D L ds ls vs ws ∧
      NodesSplit S W W' s.dirty K t (u 11) (l.length - j) (a.length - j) vs ws ∧
      HoldRun G V C S (bestSite ⟨u 2, rs, cost, m₀⟩ old (listRanges D L ds ls ++ []) base u i v)
        (bestFrame u) [] { s with marks := hs, dirty := K } t l W' c depth
          (e - bestNodesCost G V s.dirty.card (l.length - j) (a.length - j)) x.regs x.mem := by
  unfold bestNodesCost at cheap ⊢
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := run.rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  obtain ⟨back, bchain, bnode, bblock, bprev, slow⟩ := run.slots
  replace run := run.hold
  have thread := run.thread
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).nodes rt lib coins type elem code jumps locks index
    views ?_ ?_ deep ?_ ?_ chain fork pos two status ?_ ?_ with
      [D, L, ds, ls, vs, ws, K, hs, W', q₁, heap₁] ⟨r₁₀, r₁₁, lists, split⟩
  obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega :
    0 < a.length))
  go_run 12
  hold_call (run.scratch lib coins ?_ ?_ ?_).stretch
    (rs := switchRanges (u 2 + 18446744073709551328#64))
    (ls := (u 2 + 18446744073709551328#64, 288) :: (u 2 + 18446744073709551328#64 + 296#64, 24) ::
      switchRanges (u 2 + 18446744073709551328#64)) lib coins ?_ ?_ ?_ fun now =>
        leads_bestLog rt jumps parts types logs logger deep now frame ?_ ?_ run.thread chain ?_
      with [q₂, heap] ⟨⟩
  clear code
  go_run
  refine .done ⟨D, L, ds, ls, vs, ws, K, hs, W', heap₁, ⟨rfl, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    lists.same fun r mem => run.quiet r (List.mem_append_left _ mem), split,
      (run.scratch lib coins ?_ ?_ ?_).less (.refl _) (fun _ mem => nomatch mem) ?_⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
