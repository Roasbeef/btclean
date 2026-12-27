import BtcLean.Impl.ISA.RV64.Chain.HoldCalls
import BtcLean.Impl.ISA.RV64.Chain.HoldContext
import BtcLean.Impl.ISA.RV64.Chain.HoldFind
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.JoinParts
import BtcLean.Impl.ISA.RV64.Chain.JoinSlots

/-!
  # The first part of btcd's maybeAcceptBlock

  The function looks for the node of the parent and checks its status. Then it calls
  checkBlockContext.

  Checked claims:
  * `leads_joinStart`: this part of the function. It has three results.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {n ms hs : List (Word × Nat)} {s : BestStore} {t p x back' w₁ w₂ z : Word}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState} {depth e k : Nat} {u : Nat → Word}
  {m : Memory} {st : ChainState} {B : BtcLean.Block} {bs : List Word}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop} {f : List (BitVec 8) → Word}

/-- The height of the new block as a 32-bit integer. -/
private theorem next_height {n : Nat} (low : n + 1 < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((BitVec.signExtend 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 n)) + 1#64) >>> 0)) = BitVec.ofNat 64 (n + 1) := by
  have small : BitVec.ofNat 64 n < 0x7fffffff#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by change n < 2147483647; omega)
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 n = v at small ⊢
  bv_decide

set_option maxRecDepth 65536 in
/-- The start of the function. The frame is already in the state `run`. -/
theorem leads_joinStart (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (index : Linked G.p BtcdIndexRV64.image m) (code : BlockContextCode G m)
    (parts : Linked G.p JoinPart.image m)
    (given : ContextGiven G C S H.b p st.headers w₁ w₂ good last)
    (block : NewBlock G C S c.stored x bs B) (lends : Lends G C S H.b x B)
    (run : HoldRun G V C S H ((x + 8#64, 64) :: joinFrame H) n s t l W c depth e
      (Btcd.RiscV.put u 2 H.sp) m)
    (store : JoinStore G S H x bs hs ms s.ranges)
    (nodes : V.nodes H.base (S.data (H.i + 48#64)) ms f k) (own : Within S.I (H.i + 48#64, 8))
    (found : f (hashKey B.header.prevBlockHash) = p) (chain : ChainAt G S p st.headers)
    (some : st.headers ≠ []) (status : (p + 112#64, 1) ∈ s.status)
    (caches : List.Forall₂ (Caches G m hs) bs B.txs.val) {j : Nat}
    (cells : BlockCells G S m hs x B j)
    (word : readLE m (H.b + 240#64) 8 = w₁) (word' : readLE m (H.b + 248#64) 8 = w₂)
    (taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64) (deep : G.deep + 1016 ≤ depth)
    (bound : (readLE S.start (G.thread + 16#64) 8).toNat < (H.sp + 128#64).toNat)
    (top' : u 2 = H.sp + 136#64) (frame : Owned G.p.readable G.p.writable 8 (H.sp, 136))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 144#64, 24))
    (cell : Owned G.p.readable G.p.writable 8 (x + 8#64, 64)) (thread : u 27 = G.thread)
    (link : u 1 = back') (even : back'.toNat % 2 = 0)
    (a₀ : u 10 = H.b) (a₁ : u 11 = x) (a₂ : BitVec.setWidth 64 (BitVec.setWidth 32 (u 12)) = z)
    (slow : z &&& 1#64 = 0#64) (cheap : contextCost G B.txs.val ≤ e) :
    Leads G.p G.lib ⟨0x2d9b28#64, u, m⟩ fun o =>
      LockAt o.mem (H.b + 124#64) 1#64 0xc0000000#64 0#64 ∧
      ((o.pc = 0x2d9cde#64 ∧ W p &&& 12#64 ≠ 0#64 ∧ readLE o.mem H.sp 8 = back' ∧
          readLE o.mem (H.sp + 72#64) 8 = S.data x + 4#64 ∧
          HoldRun G V C S H ((x + 8#64, 64) :: joinFrame H) n s t l W c depth e o.regs o.mem) ∨
        (o.pc = back' ∧ o.regs 2 = H.sp + 136#64 ∧ o.regs 27 = G.thread ∧
          o.regs 11 = ruleErrorTable ∧ ContextAnswer C st B good last ruleErrorTable ∧
          ∃ q, HoldRun G V C S { H with kept := ms } (joinFrame H) n s t l W c depth 0 q o.mem) ∨
        o.pc = 0x2d9ba8#64 ∧ JoinSlots H.sp back' H.b x z o.mem ∧
          readLE o.mem (H.sp + 64#64) 8 = p ∧ W p &&& 12#64 = 0#64 ∧
          BlockPasses C.pow C.params st B ∧ ∃ new,
          HoldRun G V C S { H with kept := ms } (joinFrame H) n
            { s with coins := blockRanges x bs (hs ++ new) ++ s.coins } t l W
            { c with blocks := fun y B' n' => c.blocks y B' n' ∨ y = x ∧ B' = B ∧ n' = st.height }
            depth (e - contextCost G B.txs.val) o.regs o.mem) := by
  have guard := run.now.world.guard
  have guard_in := run.now.world.guard_in
  have still := run.now.world.still
  obtain ⟨jumps, work, header, context, points, time, block', witness, merkle, sizes⟩ := code
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := run.site
  have box := block.box.shown
  have boxOwn := block.box.own
  have msg := block.box.msg.shown
  have msgOwn := block.box.msg.own
  have parent := block.box.msg.header.previous
  unfold Given.data at msg msgOwn parent
  obtain ⟨h', l', eq⟩ := List.exists_cons_of_ne_nil some
  have node := (eq ▸ chain : ChainAt G S p (h' :: l')).1
  have nodeShown := node.shown
  have nodeOwn := node.own
  have height := node.height
  have low := node.low
  have quiet := run.quiet
  hold_facts
  clear top
  go_run
  rw [ite_eq_left bound]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).findInput lib coins index ?_ ?_ (by omega) own nodes
    store.kept store.offs ?_ parent ?_ with [q₁, heap₁] at_
  replace taken : LockAt heap₁ (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  have still₁ : Same (x + 8#64, 64) m heap₁ := by region
  rw [found] at at_
  have ne : p ≠ 0#64 := fun no => some (chain.nil_iff.mp no)
  go_run
  rw [ite_eq_right ne]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).status lib coins index ?_ (by omega) ?_ ?_ ?_
    with [q₂, heap] bits
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  have still₂ : Same (x + 8#64, 64) m heap := fun y hit =>
    ((by region : Same (x + 8#64, 64) heap₁ heap) y hit).trans (still₁ y hit)
  go_run
  by_cases clean : W p &&& 12#64 = 0#64
  · rw [ite_eq_left clean]
    go_run
    have height' : st.height = l'.length + 1 := by unfold ChainState.height; rw [eq]; rfl
    have quiet' {v : Memory} (h : Changes [(x + 64#64, 4)] heap v) :
        ∀ r ∈ H.kept, Same r m v := fun r mem y hit =>
      ((run.scratch lib coins (h.parts (List.forall_mem_singleton.mpr
        ⟨_, .head _, by region⟩)) rfl rfl).quiet r mem y hit).trans
        (quiet r mem y hit).symm
    refine (run.scratch lib coins ?_ ?_ ?_).context lib coins
      ⟨jumps, work, header, context, points, time, block', witness, merkle, sizes⟩ given block lends
      store chain some ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ cheap
      (fun new q₃ heap₃ ⟨nil, passes⟩ run spares frozen => ?_)
      (fun q₃ heap₃ ⟨table, answer⟩ run spares frozen => ?_)
    all_goals try hold_side
    · exact caches_same caches (fun r mem => quiet' (by region) r
        (store.grants r (List.mem_append_left _ mem)).1) (fun _ => id) fun r mem =>
          quiet' (by region) r (store.grants r (List.mem_append_right _ mem)).1
    · refine cells.same (fun y hit => ?_) ?_ (fun _ => id) fun r mem => quiet' (by region) r
        (store.grants r (List.mem_append_right _ mem)).1
      · have inside : Hits (x + 8#64, 64) y :=
          (show Part (x + 8#64, 56) (x + 8#64, 64) by region) y hit
        exact .trans ((by region : Same (x + 8#64, 56) heap _) y hit) (still₂ y inside)
      · simp only [readMemory]
        rw [height']
        exact next_height low
    · rw [a₂]
      exact slow
    · rv_transport frozen
      have taken' : LockAt heap₃ (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
      go_run
      refine .done ⟨taken', .inr (.inr ⟨rfl, ⟨by simp only [readMemory], by simp only [readMemory],
        by simp only [readMemory], ?_⟩, by simp only [readMemory], clean, passes, new, run⟩)⟩
      simp only [readMemory]
      exact a₂
    · rv_transport frozen
      have taken' : LockAt heap₃ (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
      have top : q₃ 2 = H.sp := run.top
      go_run
      go_run
      rw [even_target _ even]
      exact .done ⟨taken', .inr (.inl ⟨rfl, rfl, run.thread, rfl, answer, q₃,
        run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (Nat.zero_le _)⟩)⟩
  · rw [ite_eq_right clean]
    exact .done ⟨taken, .inl ⟨rfl, clean, by simp only [readMemory], by simp only [readMemory],
      run.scratch lib coins (by hold_side) (by hold_side) (by hold_side)⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
