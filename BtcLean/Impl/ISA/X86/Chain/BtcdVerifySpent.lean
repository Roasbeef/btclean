import BtcLean.Impl.ISA.X86.Chain.DetachCells
import BtcLean.Impl.ISA.X86.Chain.DetachSlots
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.HoldUndo
import BtcLean.Impl.ISA.X86.Chain.SwitchTypes
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifySite
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity loads the coins that a block has spent on x86-64

  Checked claims:
  * `leads_verifySpent`: the third part of an iteration loads the coins from the database.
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
  {B : BtcLean.Block}

set_option maxRecDepth 65536 in
/-- The third part of an iteration loads the coins that the block has spent. -/
theorem leads_verifySpent (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J k m) (cells : DetachCells H.sp y v x z w m)
    (own₄ : Owned (reads G.p) (writes G.p) 8 (x, 8))
    (own₅ : Owned (reads G.p) (writes G.p) 8 (z, 16))
    (run : HoldRun G V C S H ((z, 16) :: (x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (loaded : c.blocks w B i) (member : B ∈ c.chain)
    (fits : c.count + B.size ≤ T) (cheap : C.cost T + 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x7a9a29#64, q, o, m, fs⟩ fun out => out.pc = 0x7a9af9#64 ∧ out.fsBase = fs ∧
      ∃ u a b cs j,
      j ≤ c.count + B.size ∧
        HoldRun G V C S H ((u, 24) :: (z, 16) :: (x, 8) :: verifyFrame H.sp J) n
        { s with coins := cs } t l W { c with
          spent := fun r B' => c.spent r B' ∨ r = (a, b) ∧ B' = B
          count := j } depth (e - (C.cost T + 2 * G.fee)) out.regs out.mem ∧
        VerifySlots H.sp H.b p J out.mem ∧ DetachSlots H.sp J k out.mem ∧
        DetachCells H.sp y v x z w out.mem ∧ Owned (reads G.p) (writes G.p) 8 (u, 24) ∧
        readLE out.mem (H.sp + 368#64) 8 = u ∧ readLE out.mem u 8 = a ∧
        readLE out.mem (u + 8#64) 8 = b ∧
        Same (J.one, 8 * J.vs.length) m out.mem ∧ Same (J.two, 24 * J.vs.length) m out.mem := by
  obtain ⟨back, base, chain, down, up, place, room, three⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := loop
  obtain ⟨element, node, cell, error, pointer⟩ := cells
  obtain ⟨shown₁, input₁, shown₂, input₂, method, low⟩ := id store
  have type₁ : Within S.I (0x9cd1e0#64, 48) := types.spent.own
  have type₂ : Within S.I (0xa60b00#64, 48) := types.undo.own
  have bytes₁ : readLE S.start 0x9cd1e0#64 8 = 24#64 := types.spent.read 0 8 24 (by decide)
  have bytes₂ : readLE S.start 0xa60b00#64 8 = 32#64 := types.undo.read 0 8 32 (by decide)
  have flag := rt.flag
  x_hold_facts
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).object rt lib coins ?_ deep 24 8
    ?_ ?_ (by decide) rfl rfl ?_ with [q₁, g₁, heap] ⟨own₆, zeros₁⟩
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).object rt lib coins ?_ deep 32 8
    ?_ ?_ (by decide) rfl rfl ?_ with [q₂, g₂, heap] ⟨own₇, zeros₂⟩
  xgo_run
  x_hold_meet 0x7a9a9e [1 ↦ q₁ 0, 2 ↦ z, 6 ↦ x, 0] with q₃ heap
  xgo_run
  x_hold_call (run.enter lib coins ?_ ?_ ?_).spent (x := x) (y := q₁ 0) (z := z) (B := B)
    (j := i) (T := T) lib coins undo code store deep' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    member ?_ ?_ with [cs, j, q₄, g₄, heap] ⟨le, ok⟩
  obtain ⟨a, first⟩ : ∃ a, readLE heap (q₁ 0) 8 = a := ⟨_, rfl⟩
  obtain ⟨b, second⟩ : ∃ b, readLE heap (q₁ 0 + 8#64) 8 = b := ⟨_, rfl⟩
  simp only [first, second] at run
  xgo_run
  x_hold_meet 0x7a9aec [1 ↦ z, 0 ↦ 0#64, 3] with q₅ heap
  xgo_run
  refine .done ⟨rfl, rfl, q₁ 0, a, b, cs, j, ?_, (run.stores lib coins ?_ ?_).less
    (List.sublist_cons_self _ _) (fun r mem => ⟨r, .tail _ (.tail _ mem), .refl⟩) ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, own₆, ?_, ?_,
    ?_, ?_, ?_⟩
  all_goals x_hold_side

end BtcLean.Impl.ISA.X86.Chain
