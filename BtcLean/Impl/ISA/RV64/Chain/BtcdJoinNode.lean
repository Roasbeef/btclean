import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.BestCode
import BtcLean.Impl.ISA.RV64.Chain.BestGiven
import BtcLean.Impl.ISA.RV64.Chain.BestLibs
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.RV64.Chain.Go.NewInputs
import BtcLean.Impl.ISA.RV64.Chain.HoldAdd
import BtcLean.Impl.ISA.RV64.Chain.HoldInit
import BtcLean.Impl.ISA.RV64.Chain.HoldMemory
import BtcLean.Impl.ISA.RV64.Chain.HoldNext
import BtcLean.Impl.ISA.RV64.Chain.HoldNodes
import BtcLean.Impl.ISA.RV64.Chain.HoldOwn
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.JoinSlots

/-!
  # The part of btcd's maybeAcceptBlock that makes a node

  The index has no node for the block. The function makes one from the header of the block, with
  the status "stored", and adds it to the index.

  Checked claims:
  * `leads_joinNode`: this part of the function.

  Unfinished: the proof is for the previous btcd pin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {n ms : List (Word × Nat)} {s : BestStore} {t g w p x back' z : Word}
  {l r : List BlockHeader} {W : Word → Word} {c : CoinState} {depth e k : Nat}
  {q : Nat → Word} {m : Memory} {h : BlockHeader} {f : List (BitVec 8) → Word}

set_option maxRecDepth 65536 in
/-- The function makes a node and adds it to the index. -/
theorem leads_joinNode (libs : BestLibs G V C H.b g w) (given : BestGiven G V S H.b H.i H.v g w)
    (code : BestCode G C m) (parts : Linked G.p BtcdBlockRV64.image m)
    (math : BigArithmetic G) (hashes : HashLibrary G) (globals : BtcdGlobals G S)
    (work : Linked G.p BtcdWorkRV64.image m) (headers : Linked G.p BtcdHeaderRV64.image m)
    (deep : G.deep + 512 ≤ depth)
    (run : HoldRun G V C S H (joinFrame H) n s t l W c depth e q m)
    (slots : JoinSlots H.sp back' H.b x z m) (parent : readLE m (H.sp + 64#64) 8 = p)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 136))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 144#64, 24))
    (nodes : V.nodes H.base (S.data (H.i + 48#64)) ms f k) (own : Within S.I (H.i + 48#64, 8))
    (grants : Grants G S H ms) (first : ∀ r ∈ ms, r ∈ H.old) (far : ∀ r ∈ ms, Away r s.ranges)
    (shown : Shown G.p.readable 8 (x, 8)) (own' : Within S.I (x, 8))
    (shown' : Shown G.p.readable 1 (S.data x, 1)) (head : HeaderAt G S (S.data x) h)
    (chain : ChainAt G S p r) (low : r.length + 1 < 2 ^ 31)
    (taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64)
    (cheap : 11 * G.fee + (V.total k + V.total s.dirty.card) ≤ e) :
    Leads G.p G.lib ⟨0x2dc0b2#64, q, m⟩ fun o => o.pc = 0x2dc0ea#64 ∧
      LockAt o.mem (H.b + 124#64) 1#64 0xc0000000#64 0#64 ∧ JoinSlots H.sp back' H.b x z o.mem ∧
      ∃ a S' N A old hs ms', o.regs 5 = a ∧ HoldNext G H A old ∧ NewInputs G H.entry.mem S S' N ∧
        ChainAt G S' a (h :: r) ∧ readLE S'.start a 8 = p ∧ (a + 112#64, 1) ∉ s.status ∧
        V.nodes o.mem (S.data (H.i + 48#64)) ms' (Function.update f (hashKey h.hash) a) (k + 1) ∧
        (∀ r ∈ ms', Fresh G A.mem o.mem old r ∧ Off G r ∧ Able G S' r) ∧
        HoldRun G V C S' ⟨A, old, ms', o.mem, H.b, H.i, H.v, H.sp⟩ (joinFrame H) []
          { s with
            status := (a + 112#64, 1) :: s.status
            marks := hs
            dirty := insert a s.dirty } t l (Function.update W a 17#64) c depth
          (e - (11 * G.fee + (V.total k + V.total s.dirty.card))) o.regs o.mem := by
  obtain ⟨rt, big, blocks, lib, coins, undo, save, works, complete, limit⟩ := id libs
  obtain ⟨types, switches, logs, list, element, closure, output, ⟨g₁, o₁, f₁, logger⟩, ⟨g', db⟩,
    site, store, update, first', cache, cache'⟩ := id given
  obtain ⟨best, jumps, locks, index, views, connects, starts, checks, coinCode⟩ := id code
  obtain ⟨back₀, chain₀, block₀, flags₀⟩ := slots
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := id site
  have type : Within S.I (0x56e900#64, 48) := types.blockNode.own
  have size : readLE S.start 0x56e900#64 8 = 120#64 := types.blockNode.read 0 8 120 (by decide)
  have flag := rt.flag
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).objectNear rt lib coins ?_ deep 120 8 ?_ ?_
    (by decide) rfl rfl ?_ ?_ with [q₁, heap] ⟨own₃, zeros⟩
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  go_run
  have some : q₁ 10 ≠ 0#64 := (run.now.made _ (.head _)).ne_zero (by decide)
  have quiet₀ : ∀ r ∈ H.kept, Same r H.base (Btcd.RiscV.storeLE 8 heap (H.sp + 128#64) (q₁ 10)) :=
    (run.scratch lib coins (q' := q₁) (by hold_side) rfl rfl).quiet
  hold_call (run.scratch lib coins ?_ ?_ ?_).init rt big math hashes lib coins jumps work headers
    types globals ?_ ?_ ?_ own₃ some (by omega) head chain low ?_ ?_ ?_ ?_ (by omega)
    with [w₁, d₁, cap, q₂, heap] ⟨chain', link, hash, quiet, news⟩
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  go_run
  replace taken : LockAt (Btcd.RiscV.storeLE 1 heap (q₁ 10 + 112#64) 17#64) (H.b + 124#64) 1#64
    0xc0000000#64 0#64 := taken.same (by region)
  replace link : readLE (Btcd.RiscV.storeLE 1 heap (q₁ 10 + 112#64) 17#64) (q₁ 10) 8 = p := by
    simp only [readMemory]
  obtain ⟨back₁, chain₁, block₁, flags₁⟩ : JoinSlots H.sp back' H.b x z
      (Btcd.RiscV.storeLE 1 heap (q₁ 10 + 112#64) 17#64) :=
    ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory]⟩
  have slot : readLE (Btcd.RiscV.storeLE 1 heap (q₁ 10 + 112#64) 17#64) (H.sp + 128#64) 8 =
    q₁ 10 := by simp only [readMemory]
  replace run := run.scratch lib coins (m' := Btcd.RiscV.storeLE 1 heap (q₁ 10 + 112#64) 17#64)
    (q' := Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q₂ 11 (q₁ 10)) 10 H.i) 5
      H.b) 1 3040544#64) (by hold_side) (by hold_side) (by hold_side)
  have still₂ := run.now.world.still
  have kept : ∀ r ∈ ms, r ∈ H.kept := fun r mem => (grants r mem).1
  have nodes := lib.nodes_same nodes fun r mem => same_all (same_all quiet₀ quiet)
    (fun r mem => run.quiet r (List.mem_append_right _ mem)) r (kept r mem)
  have made : ∀ u ∈ [(q₁ 10, 120), (w₁, 32), (d₁, 8 * cap)], Fresh G H.entry.mem
      (Btcd.RiscV.storeLE 1 heap (q₁ 10 + 112#64) 17#64) [] u :=
    List.forall_mem_cons.mpr ⟨run.now.made _ (.head _), fun u mem => (news u mem).1.last
      (run.now.held u (List.mem_append_right _ (List.mem_append_left _ mem)))⟩
  obtain ⟨own₄, granted, next⟩ := run.own (ms := ms) (ns := [(w₁, 32), (d₁, 8 * cap)]) coins
    (fun r mem => ⟨List.mem_append_right _ (grants r mem).1, (grants r mem).2⟩) made
    (fun r mem => List.mem_append_left _ mem) (fun r mem u at_ => ((news u at_).2.2.2 r
      (kept r mem)).symm) (fun r mem u at_ => ((news u at_).2.2.1 r mem).symm) far first own₃
  have byte : readLE (Btcd.RiscV.storeLE 1 heap (q₁ 10 + 112#64) 17#64) (q₁ 10 + 112#64) 1 =
    17#64 := by
    simp only [readMemory]
    decide
  have more : Extends S (S.keep (Btcd.RiscV.storeLE 1 heap (q₁ 10 + 112#64) 17#64)
    [(q₁ 10, 112), (w₁, 32), (d₁, 8 * cap)]) := extends_keep still₂
  replace chain' := (extends_more (qs := [(q₁ 10, 112), (w₁, 32), (d₁, 8 * cap)]) still still₂
    (fun r mem => ⟨r, mem, .refl⟩) (List.forall_mem_cons.mpr ⟨by region, fun r mem =>
      run.quiet r (List.mem_append_left _ mem)⟩)).chain chain'
  rw [byte] at own₄
  have unused : (q₁ 10 + 112#64, 1) ∉ s.status := fun mem => run.pool.away _
    (BestStore.rest_sub (BestStore.rest_status mem)) _ (.tail _ (.tail _ (.tail _ (.head _))))
    (q₁ 10 + 112#64) (by simp [Hits]) (by simp [Hits])
  clear run
  have run := own₄
  have data := more.data own
  rw [← data] at nodes
  generalize Btcd.RiscV.storeLE 1 heap (q₁ 10 + 112#64) 17#64 = heap₂ at *
  hold_call run.add rt lib coins jumps locks index ?_ ?_ (by omega) granted
    (ks := []) (fun _ mem => nomatch mem) (fun r mem => List.mem_append_left _ mem)
    (fun _ _ _ mem => nomatch mem) (fun r mem u at_ => (run.pool.away u at_ r
      (List.mem_append_right _ mem)).symm) (more.within own) nodes ?_ ?_ (.head _) chain' ?_ ?_
    with [ms', hs, q₃, heap₃] ⟨nodes', pool, facts⟩
  replace taken : LockAt heap₃ (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  go_run 314
  replace run := (run.host (hs := ms') pool.held (fun r mem u at_ => pool.away r mem u
    (List.mem_append_left _ at_)) fun r mem => (facts r mem).2.2)
  rw [data] at nodes'
  dsimp only [HoldSite.hosting] at run
  rw [List.append_nil] at run
  have last := run.scratch lib coins (q' := Btcd.RiscV.put q₃ 5 (q₁ 10)) .refl rfl rfl
  refine .done ⟨rfl, taken, ⟨by simp only [readMemory], by simp only [readMemory],
    by simp only [readMemory], by simp only [readMemory]⟩, q₁ 10, _, _, _, _, hs, ms',
    by go_side, ⟨next.base, next.fresh, next.ends⟩, .keep more fun r mem => ?_, chain', link,
    unused, nodes', fun r mem => ⟨(facts r mem).1, (facts r mem).2.1, pool.able r mem⟩,
    last.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega)⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (made _ (.head _)).part (by region)
  · exact made r (.tail _ mem)

end BtcLean.Impl.ISA.RV64.Chain
