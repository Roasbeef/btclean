import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.AttachCells
import BtcLean.Impl.ISA.RV64.Chain.AttachHead
import BtcLean.Impl.ISA.RV64.Chain.AttachSlots
import BtcLean.Impl.ISA.RV64.Chain.DetachSlots
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.HoldUndo
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.RV64.Chain.SwitchTypes
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifySite
import BtcLean.Impl.ISA.RV64.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity loads a block to attach

  Checked claims:
  * `leads_verifyAttach`: the first part of an iteration loads the block of the next node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v p g : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k T : Nat} {q : Nat → Word} {m : Memory}
  {B : BtcLean.Block} {a : List BtcLean.Block}

set_option maxRecDepth 65536 in
/-- The first part of an iteration loads the block of the next node. -/
theorem leads_verifyAttach (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) (block : SwitchBlock G C S c.stored v B a)
    (head : AttachHead J k q) (fits : c.count + B.size ≤ T) (cheap : C.cost T + 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2e08c0#64, q, m⟩ fun o => o.pc = 0x2e094e#64 ∧ ∃ x w cs j,
      j ≤ c.count + B.size ∧ HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n
        { s with coins := cs } t l W { c with
          blocks := fun y B' n' => c.blocks y B' n' ∨ y = w ∧ B' = B ∧ n' = a.length + 1
          count := j } depth (e - (C.cost T + 2 * G.fee)) o.regs o.mem ∧
        VerifySlots H.sp H.b p J o.mem ∧ DetachSlots H.sp J J.vs.length o.mem ∧
        AttachSlots H.sp J k o.mem ∧ AttachCells H.sp (cursor J.ls k) v x w o.mem ∧
        Owned G.p.readable G.p.writable 8 (x, 8) ∧
        Same (J.one, 8 * J.vs.length) m o.mem ∧ Same (J.two, 24 * J.vs.length) m o.mem ∧
        Same (J.three, 8 * J.ws.length) m o.mem := by
  obtain ⟨back, chain, down, up, view, room, three⟩ := slots
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := loop
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₈, r₉, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅⟩ := head
  obtain ⟨y, mem, at_, some, elem, -⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  rw [at_] at r₅ ⊢
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem)))))
  obtain ⟨-, type, value⟩ := elem
  have type₁ : Within S.I (0x555860#64, 48) := types.block.own
  have type₃ : Within S.I (0x529ec0#64, 48) := types.load.own
  have size₁ : readLE S.start 0x555860#64 8 = 8#64 := types.block.read 0 8 8 (by decide)
  have size₃ : readLE S.start 0x529ec0#64 8 = 24#64 := types.load.read 0 8 24 (by decide)
  have flag := rt.flag
  hold_facts
  go_run
  rw [ite_eq_right some]
  go_run
  hold_call (run.scratch lib coins (by region) ?_ ?_).object rt lib coins (by region) deep 8 8
    ?_ ?_ (by decide) rfl rfl ?_ ?_
    with [q₁, heap] ⟨own₄, zeros₁⟩
  go_run
  hold_call (run.scratch lib coins (by region) ?_ ?_).object rt lib coins (by region) deep 24 8
    ?_ ?_ (by decide) rfl rfl ?_ ?_ with [q₂, heap] ⟨own₅, zeros₂⟩
  go_run
  hold_meet 0x2e092c [5 ↦ q₁ 10, 6 ↦ v, 10] with q₃ heap
  obtain ⟨shown₁, input₁, shown₂, input₂, method, even⟩ := id store
  go_run
  rw [even_target _ even]
  hold_call (run.scratch lib coins (by region) ?_ ?_).load (x := q₁ 10) (y := v)
    (a := (C.after a).headers) lib coins undo code store
    deep' ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ?_) ?_ ?_ block.node block.stored ?_ fits ?_
    with [cs, j, q₄, heap] ⟨le, ok⟩
  obtain ⟨w, pointer⟩ : ∃ w, readLE heap (q₁ 10) 8 = w := ⟨_, rfl⟩
  simp only [pointer, after_length] at run
  go_run
  refine .done ⟨rfl, q₁ 10, w, cs, j, le, (run.scratch lib coins ?_ ?_ ?_).less
    (List.sublist_cons_self _ _) (fun r mem => ⟨r, .tail _ (.tail _ mem), .refl⟩) ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    own₄, ?_, ?_, ?_⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
