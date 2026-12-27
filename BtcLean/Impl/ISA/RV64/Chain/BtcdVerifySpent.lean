import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.DetachCells
import BtcLean.Impl.ISA.RV64.Chain.DetachSlots
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.HoldUndo
import BtcLean.Impl.ISA.RV64.Chain.SwitchTypes
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifySite
import BtcLean.Impl.ISA.RV64.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity loads the coins that a block has spent

  Checked claims:
  * `leads_verifySpent`: the third part of an iteration loads the coins from the database.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v p g x y z w : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e i k T : Nat} {q : Nat → Word} {m : Memory}
  {B : BtcLean.Block}

set_option maxRecDepth 65536 in
/-- The third part of an iteration loads the coins that the block has spent. -/
theorem leads_verifySpent (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J k m) (cells : DetachCells H.sp y v x z w m)
    (own₄ : Owned G.p.readable G.p.writable 8 (x, 8))
    (own₅ : Owned G.p.readable G.p.writable 8 (z, 16))
    (run : HoldRun G V C S H ((z, 16) :: (x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (loaded : c.blocks w B i) (member : B ∈ c.chain)
    (fits : c.count + B.size ≤ T) (cheap : C.cost T + 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2de0c8#64, q, m⟩ fun o => o.pc = 0x2de166#64 ∧ ∃ u a b cs j,
      j ≤ c.count + B.size ∧
        HoldRun G V C S H ((u, 24) :: (z, 16) :: (x, 8) :: verifyFrame H.sp J) n
        { s with coins := cs } t l W { c with
          spent := fun r B' => c.spent r B' ∨ r = (a, b) ∧ B' = B
          count := j } depth (e - (C.cost T + 2 * G.fee)) o.regs o.mem ∧
        VerifySlots H.sp H.b p J o.mem ∧ DetachSlots H.sp J k o.mem ∧
        DetachCells H.sp y v x z w o.mem ∧ Owned G.p.readable G.p.writable 8 (u, 24) ∧
        readLE o.mem (H.sp + 376#64) 8 = u ∧ readLE o.mem u 8 = a ∧
        readLE o.mem (u + 8#64) 8 = b ∧
        Same (J.one, 8 * J.vs.length) m o.mem ∧ Same (J.two, 24 * J.vs.length) m o.mem := by
  obtain ⟨back, chain, down, up, place, room, three⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := loop
  obtain ⟨element, node, cell, error, pointer⟩ := cells
  obtain ⟨shown₁, input₁, shown₂, input₂, method, even⟩ := id store
  have type₁ : Within S.I (0x499900#64, 48) := types.spent.own
  have type₂ : Within S.I (0x52c1e0#64, 48) := types.undo.own
  have bytes₁ : readLE S.start 0x499900#64 8 = 24#64 := types.spent.read 0 8 24 (by decide)
  have bytes₂ : readLE S.start 0x52c1e0#64 8 = 32#64 := types.undo.read 0 8 32 (by decide)
  have flag := rt.flag
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).object rt lib coins ?_ deep 24 8
    ?_ ?_ (by decide) rfl rfl ?_ ?_ with [q₁, heap] ⟨own₆, zeros₁⟩
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).object rt lib coins ?_ deep 32 8
    ?_ ?_ (by decide) rfl rfl ?_ ?_ with [q₂, heap] ⟨own₇, zeros₂⟩
  go_run
  hold_meet 0x2de11a [5 ↦ q₁ 10, 6 ↦ z, 7 ↦ x, 10] with q₃ heap
  go_run
  rw [even_target _ even]
  hold_call (run.scratch lib coins ?_ ?_ ?_).spent (x := x) (y := q₁ 10) (z := z) (B := B)
    (j := i) (T := T) lib coins undo code store deep' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    member ?_ ?_ ?_ with [cs, j, q₄, heap] ⟨le, ok⟩
  · simp only [readMemory]
    exact loaded
  obtain ⟨a, first⟩ : ∃ a, readLE heap (q₁ 10) 8 = a := ⟨_, rfl⟩
  obtain ⟨b, second⟩ : ∃ b, readLE heap (q₁ 10 + 8#64) 8 = b := ⟨_, rfl⟩
  simp only [first, second] at run
  go_run
  hold_meet 0x2de15e [5 ↦ z, 10 ↦ 0#64, 11] with q₅ heap
  go_run 158
  refine .done ⟨rfl, q₁ 10, a, b, cs, j, ?_, (run.scratch lib coins ?_ ?_ ?_).less
    (List.sublist_cons_self _ _) (fun r mem => ⟨r, .tail _ (.tail _ mem), .refl⟩) ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, own₆, ?_, ?_,
    ?_, ?_, ?_⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
