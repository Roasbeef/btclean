import BtcLean.Impl.ISA.X86.Chain.AttachCells
import BtcLean.Impl.ISA.X86.Chain.AttachHead
import BtcLean.Impl.ISA.X86.Chain.AttachSlots
import BtcLean.Impl.ISA.X86.Chain.DetachSlots
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.HoldUndo
import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock
import BtcLean.Impl.ISA.X86.Chain.SwitchTypes
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifySite
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity loads a block to attach on x86-64

  Checked claims:
  * `leads_verifyAttach`: the first part of an iteration loads the block of the next node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView cursor mem_elements)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v p g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k T : Nat} {q : Nat → Word} {o : Flags} {m : Memory}
  {B : BtcLean.Block} {a : List BtcLean.Block}

set_option maxRecDepth 65536 in
/-- The first part of an iteration loads the block of the next node. -/
theorem leads_verifyAttach (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) (block : SwitchBlock G.base C S c.stored v B a)
    (head : AttachHead J k q) (fits : c.count + B.size ≤ T) (cheap : C.cost T + 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x7a6e41#64, q, o, m, fs⟩ fun out => out.pc = 0x7a6f18#64 ∧ out.fsBase = fs ∧
      ∃ x w cs j,
      j ≤ c.count + B.size ∧ HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n
        { s with coins := cs } t l W { c with
          blocks := fun y B' n' => c.blocks y B' n' ∨ y = w ∧ B' = B ∧ n' = a.length + 1
          count := j } depth (e - (C.cost T + 2 * G.fee)) out.regs out.mem ∧
        VerifySlots H.sp H.b p J out.mem ∧ DetachSlots H.sp J J.vs.length out.mem ∧
        AttachSlots H.sp J k out.mem ∧ AttachCells H.sp (cursor J.ls k) v x w out.mem ∧
        Owned (reads G.p) (writes G.p) 8 (x, 8) ∧
        Same (J.one, 8 * J.vs.length) m out.mem ∧ Same (J.two, 24 * J.vs.length) m out.mem ∧
        Same (J.three, 8 * J.ws.length) m out.mem := by
  obtain ⟨back, base, chain, down, up, view, room, three⟩ := slots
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
  have type₁ : Within S.I (0xa6bb40#64, 48) := types.block.own
  have type₃ : Within S.I (0xa405a0#64, 48) := types.load.own
  have size₁ : readLE S.start 0xa6bb40#64 8 = 8#64 := types.block.read 0 8 8 (by decide)
  have size₃ : readLE S.start 0xa405a0#64 8 = 24#64 := types.load.read 0 8 24 (by decide)
  have flag := rt.flag
  xhold_facts
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  xhold_call (run.enter lib coins (by region) ?_ ?_).object rt lib coins (by region) deep 8 8
    ?_ ?_ (by decide) rfl rfl ?_
    with [q₁, g₁, heap] ⟨own₄, zeros₁⟩
  xgo_run
  xhold_call (run.enter lib coins (by region) ?_ ?_).object rt lib coins (by region) deep 24 8
    ?_ ?_ (by decide) rfl rfl ?_ with [q₂, g₂, heap] ⟨own₅, zeros₂⟩
  xgo_run
  xhold_meet 0x7a6eeb [1 ↦ q₁ 0, 2 ↦ v, 0] with q₃ heap
  obtain ⟨shown₁, input₁, shown₂, input₂, method, low⟩ := id store
  xgo_run
  xhold_call (run.enter lib coins (by region) ?_ ?_).load (x := q₁ 0) (y := v)
    (a := (C.after a).headers) lib coins undo code store
    deep' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ?_) ?_ ?_ block.node block.stored fits ?_
    with [cs, j, q₄, g₄, heap] ⟨le, ok⟩
  obtain ⟨w, pointer⟩ : ∃ w, readLE heap (q₁ 0) 8 = w := ⟨_, rfl⟩
  simp only [pointer, after_length] at run
  xgo_run
  refine .done ⟨rfl, rfl, q₁ 0, w, cs, j, le, (run.stores lib coins ?_ ?_).less
    (List.sublist_cons_self _ _) (fun r mem => ⟨r, .tail _ (.tail _ mem), .refl⟩) ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    own₄, ?_, ?_, ?_⟩
  all_goals xhold_side

end BtcLean.Impl.ISA.X86.Chain
