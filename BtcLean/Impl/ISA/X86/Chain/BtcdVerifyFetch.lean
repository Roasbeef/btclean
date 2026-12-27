import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.X86.Chain.DetachCells
import BtcLean.Impl.ISA.X86.Chain.DetachSlots
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.HoldUndo
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifySite
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity looks up the coins of a block to detach on x86-64

  Checked claims:
  * `leads_verifyFetch`: the second part of an iteration compares the hash of the block with
    that of the node. Then it looks up the coins that the block spends.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v p g x y z w fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e i k T : Nat} {q : Nat → Word} {o : Flags} {m : Memory}
  {B : BtcLean.Block} {a vs : List BtcLean.Block}

set_option maxRecDepth 65536 in
/-- The second part of an iteration looks up the coins that the block spends. -/
theorem leads_verifyFetch (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J k m) (cells : DetachCells H.sp y v x z w m)
    (own₄ : Owned (reads G.p) (writes G.p) 8 (x, 8))
    (own₅ : Owned (reads G.p) (writes G.p) 8 (z, 16))
    (run : HoldRun G V C S H ((z, 16) :: (x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (block : SwitchBlock G.base C S c.stored v B a) (loaded : c.blocks w B i)
    (settled : c.ahead = none) (view : c.view = some (p, vs))
    (fits : c.count + 2 * B.size ≤ T) (cheap : 2 * C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x7a68e9#64, q, o, m, fs⟩ fun out => out.pc = 0x7a6989#64 ∧ out.fsBase = fs ∧
      ∃ cs j,
      j ≤ c.count + 2 * B.size ∧ HoldRun G V C S H ((z, 16) :: (x, 8) :: verifyFrame H.sp J) n
        { s with coins := cs } t l W { c with inputs := some B, count := j } depth
          (e - 2 * C.cost T) out.regs out.mem ∧
        VerifySlots H.sp H.b p J out.mem ∧ DetachSlots H.sp J k out.mem ∧
        DetachCells H.sp y v x z w out.mem ∧
        Same (J.one, 8 * J.vs.length) m out.mem ∧ Same (J.two, 24 * J.vs.length) m out.mem := by
  obtain ⟨back, base, chain, down, up, place, room, three⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := loop
  obtain ⟨element, node, cell, error, pointer⟩ := cells
  have flag := rt.flag
  have shown : Shown (reads G.p) _ _ := block.node.1.shown
  x_hold_facts
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).hash (B := B) (j := i) (T := T) lib coins undo code
    deep' ?_ ?_ ?_ ?_ ?_ with [cs, j, q₁, g₁, heap] ⟨le, shown₁, last, -, bytes⟩
  have off : Apart (q₁ 0, 32) (H.sp, 408) := HoldCore.beside run.toHoldRun last high
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).equal lib coins blocks ?_ deep B.header.hash
    B.header.hash block.node.1.hash ?_ ?_ (fun k lt => ?_) ?_
    with [q₂, g₂, heap] equal
  case refine_6 => exact HoldCore.lasting run.toHoldRun last (by region)
  case refine_7 =>
    have same : Same (q₁ 0, 32) heap (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap
        (H.sp + 360#64) (v + 16#64)) H.sp 8022309#64) := by region
    exact (same _ (hits_offset (B.header.hash.2 ▸ lt))).trans (bytes k lt)
  rw [ite_eq_left trivial] at equal
  xgo_run
  rw [ite_eq_right (by rw [equal]; decide)]
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).fetch (B := B) (j := i) (p := p) (vs' := a) (T := T)
    lib coins undo code deep' ?_ ?_ cache' ?_ ?_ settled ?_ view block.passes ?_ ?_
    with [cs', j', q₃, g₃, heap] ⟨le', ok⟩
  xgo_run
  x_hold_meet 0x7a6978 [2 ↦ z, 0 ↦ 0#64, 3] with q₄ heap
  xgo_run
  refine .done ⟨rfl, rfl, cs', j', ?_, (run.stores lib coins ?_ ?_).less
    (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals x_hold_side

end BtcLean.Impl.ISA.X86.Chain
