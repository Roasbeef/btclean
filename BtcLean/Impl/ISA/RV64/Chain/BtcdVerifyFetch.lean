import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.DetachCells
import BtcLean.Impl.ISA.RV64.Chain.DetachSlots
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.HoldUndo
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifySite
import BtcLean.Impl.ISA.RV64.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity looks up the coins of a block to detach

  Checked claims:
  * `leads_verifyFetch`: the second part of an iteration compares the hash of the block with
    that of the node. Then it looks up the coins that the block spends.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v p g x y z w : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e i k T : Nat} {q : Nat → Word} {m : Memory}
  {B : BtcLean.Block} {a vs : List BtcLean.Block}

set_option maxRecDepth 65536 in
/-- The second part of an iteration looks up the coins that the block spends. -/
theorem leads_verifyFetch (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J k m) (cells : DetachCells H.sp y v x z w m)
    (own₄ : Owned G.p.readable G.p.writable 8 (x, 8))
    (own₅ : Owned G.p.readable G.p.writable 8 (z, 16))
    (run : HoldRun G V C S H ((z, 16) :: (x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (block : SwitchBlock G C S c.stored v B a) (loaded : c.blocks w B i)
    (settled : c.ahead = none) (view : c.view = some (p, vs))
    (fits : c.count + 2 * B.size ≤ T) (cheap : 2 * C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x2e0538#64, q, m⟩ fun o => o.pc = 0x2e05a0#64 ∧ ∃ cs j,
      j ≤ c.count + 2 * B.size ∧ HoldRun G V C S H ((z, 16) :: (x, 8) :: verifyFrame H.sp J) n
        { s with coins := cs } t l W { c with inputs := some B, count := j } depth
          (e - 2 * C.cost T) o.regs o.mem ∧
        VerifySlots H.sp H.b p J o.mem ∧ DetachSlots H.sp J k o.mem ∧
        DetachCells H.sp y v x z w o.mem ∧
        Same (J.one, 8 * J.vs.length) m o.mem ∧ Same (J.two, 24 * J.vs.length) m o.mem := by
  obtain ⟨back, chain, down, up, place, room, three⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := loop
  obtain ⟨element, node, cell, error, pointer⟩ := cells
  have flag := rt.flag
  have shown := block.node.1.shown
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).hash (B := B) (j := i) (T := T) lib coins undo code
    deep' ?_ ?_ ?_ ?_ ?_ ?_ with [cs, j, q₁, heap] ⟨le, shown₁, last, -, bytes⟩
  have off : Apart (q₁ 10, 32) (H.sp, 408) := run.beside last high
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).equal lib coins blocks ?_ deep B.header.hash
    B.header.hash block.node.1.hash ?_ (run.lasting last ?_) (fun k lt => ?_) ?_ ?_
    with [q₂, heap] equal
  case refine_7 =>
    have same : Same (q₁ 10, 32) heap (Btcd.RiscV.storeLE 8 heap (H.sp + 368#64) (v + 16#64)) := by
      region
    exact (same _ (hits_offset (B.header.hash.2 ▸ lt))).trans (bytes k lt)
  rw [ite_eq_left trivial] at equal
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).fetch (B := B) (j := i) (p := p) (vs' := a) (T := T)
    lib coins undo code deep' ?_ ?_ cache' ?_ ?_ settled ?_ view block.passes ?_ ?_ ?_
    with [cs', j', q₃, heap] ⟨le', ok⟩
  go_run
  hold_meet 0x2e0598 [5 ↦ z, 10 ↦ 0#64, 11] with q₄ heap
  go_run 104
  refine .done ⟨rfl, cs', j', ?_, (run.scratch lib coins ?_ ?_ ?_).less
    (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
