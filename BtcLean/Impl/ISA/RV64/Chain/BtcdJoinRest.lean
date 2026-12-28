import BtcLean.Impl.ISA.RV64.Chain.BestCode
import BtcLean.Impl.ISA.RV64.Chain.BestGiven
import BtcLean.Impl.ISA.RV64.Chain.BestLibs
import BtcLean.Impl.ISA.RV64.Chain.BlockSettled
import BtcLean.Impl.ISA.RV64.Chain.HoldBest
import BtcLean.Impl.ISA.RV64.Chain.HoldFlush
import BtcLean.Impl.ISA.RV64.Chain.JoinNotice
import BtcLean.Impl.ISA.RV64.Chain.JoinSlots

/-!
  # The last part of btcd's maybeAcceptBlock

  The index has a node for the new block. The function saves the index and calls connectBestChain.
  If there is no error, then it tells the subscribers about the block.

  Checked claims:
  * `leads_joinRest`: this part of the function up to its return.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {n : List (Word × Nat)} {s : BestStore} {t a g w k x back' z : Word} {W : Word → Word}
  {c : CoinState} {depth d e : Nat} {q : Nat → Word} {m : Memory} {B : BtcLean.Block}
  {bs : List BtcLean.Block}

/-- This part of the function costs at most this much. The best chain has the blocks `cs`. -/
def joinRestCost (G : Program) (V : IndexView) (C : CoinView) (n : Nat)
    (bs cs : List BtcLean.Block) : Nat :=
  3 * G.fee + chosenCost G V C n 0 bs cs +
    C.cost (chosenCount C n bs cs + (bs.headD C.params.genesis).size)

set_option maxRecDepth 65536 in
/-- The rest of the function. -/
theorem leads_joinRest (libs : BestLibs G V C H.b g w) (given : BestGiven G V S H.b H.i H.v g w)
    (code : BestCode G C m)
    (joins : Linked G.p BtcdBlockRV64.image m) (deep : G.deep + 1176 ≤ d)
    (deep' : C.deep + 664 ≤ d) (split : d + 288 ≤ depth)
    (run : HoldRun G V C S H (joinFrame H) n s t (C.after c.chain).headers W c depth e q m)
    (slots : JoinSlots H.sp back' H.b x z m) (even : back'.toNat % 2 = 0)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 136))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 144#64, 24)) (node : q 5 = a)
    (choice : ChainChoice G C S s.status c.stored k W a t c.chain)
    (known : KnownAt G C S s.status c.stored k a (B :: bs)) (settled : c.ahead = none)
    (block : c.blocks x B (bs.length + 1)) (few : bs.length + 1 < 2 ^ 27)
    (few' : c.chain.length < 2 ^ 27) (shown : Shown G.p.readable 8 (x, 8))
    (own : Within S.I (x, 8)) (shown' : Shown G.p.readable 1 (S.data x, 1))
    (previous : Text G S (S.data x + 4#64) B.header.prevBlockHash.bytes)
    (slow : z &&& 1#64 = 0#64) (lock : Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24))
    (taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64)
    (cheap : joinRestCost G V C c.count (B :: bs) c.chain ≤ e) :
    Leads G.p G.lib ⟨0x2dc0ea#64, q, m⟩ fun o => o.pc = back' ∧ o.regs 2 = H.sp + 136#64 ∧
      o.regs 27 = G.thread ∧ LockAt o.mem (H.b + 124#64) 1#64 0xc0000000#64 0#64 ∧
      ∃ s' t' W' c' q', HoldRun G V C S H (joinFrame H) n s' t' (C.after c'.chain).headers W' c'
        depth 0 q' o.mem ∧ BlockSettled G C S a k s s' t' W W' c c' (B :: bs) o.regs ∧
        s'.dirty = ∅ ∧ c'.count ≤ chosenCount C c.count (B :: bs) c.chain + B.size := by
  unfold joinRestCost at cheap
  rw [List.headD_cons] at cheap
  obtain ⟨rt, big, blocks, lib, coins, undo, save, works, complete, limit⟩ := id libs
  obtain ⟨types, switches, logs, list, element, closure, output, ⟨g₁, o₁, f₁, logger⟩, ⟨g', db⟩,
    site, store, update, first, cache, cache'⟩ := id given
  obtain ⟨best, jumps, locks, index, views, connects, starts, checks, coinCode⟩ := id code
  obtain ⟨back₀, chain₀, block₀, flags₀⟩ := slots
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := id site
  subst node
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).flush rt lib coins db works closure jumps locks index
    ?_ ?_ (by omega) ?_ ?_ (by omega) with [hs, q₁, heap] zero
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).best libs given ?_ ?_ ?_ (by omega) (by omega) split
    ?_ ?_ ?_ ?_ ?_ choice known settled block few few' shown own shown' previous ?_
    with [s', t', W', c', q₂, heap] ⟨out, count, clean⟩
  · rw [Finset.card_empty]
    omega
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  rcases id out.answer with zero | ⟨bad, refuted⟩
  · go_run
    refine ((leads_joinNotice lib coins save locks joins coinCode (run.scratch lib coins ?_ ?_ ?_)
      (d := d) (b := joinLeft H) (T := chosenCount C c.count (B :: bs) c.chain + B.size)
      (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ joinFrame_split
      (owned_prefix (n := 56) (al := 8) (by go_side) (by decide) rfl) lock first ?_ ?_ ?_
      (taken.same (by region)) out.settled (out.blocks _ _ _ block) (by omega)
      ?_).frozen G.keep).bind ?_
    all_goals try hold_side
    · unfold joinLeft
      exact Separate.away (l := [(H.sp + 8#64, 16), (H.b + 124#64, 24)]) (by go_separate)
    · rw [Finset.card_empty]
      omega
    rintro ⟨at₁, q₃, heap₃⟩ ⟨⟨here, same, taken, cs, j, few, run⟩, frozen⟩
    dsimp only at here same taken run frozen
    rv_transport frozen
    subst here
    obtain ⟨old, old', -⟩ := List.forall_mem_cons.mp same |>.imp_right List.forall_mem_cons.mp
    hold_facts
    go_run
    have back₁ : readLE heap₃ H.sp 8 = back' :=
      (old.read (by region)).trans (by simp only [readMemory])
    rw [back₁, even_target _ even]
    exact .done ⟨rfl, rfl, run.thread, taken, { s' with coins := cs }, t', W',
      { c' with count := j }, q₃, run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (Nat.zero_le _),
      ⟨out.choice, out.status, out.stored, out.blocks, out.settled, .inl (by go_side), out.chain,
        out.marked⟩, clean trivial, by
        dsimp only
        omega⟩
  · go_run
    rw [even_target _ even]
    exact .done ⟨rfl, rfl, run.thread, taken, s', t', W', c', q₂,
      run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (Nat.zero_le _),
      { out with answer := .inr ⟨by go_side, refuted⟩ }, clean trivial, by omega⟩

end BtcLean.Impl.ISA.RV64.Chain
