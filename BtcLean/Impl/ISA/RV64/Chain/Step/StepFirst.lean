import BtcLean.Impl.ISA.RV64.Chain.Step.Climbing
import BtcLean.Impl.ISA.RV64.Chain.Step.StepDisconnect
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPath

/-!
  # The start of the connection of blocks in Core's chain activation on RV64

  Checked claims:
  * `leads_stepFirst`: the program creates an empty vector and loads the height of the last common
    block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell f t x y : Word} {a c k : Nat}
  {r u : Nat → Word} {m heap : Memory} {V : ChainView} {R ts : List (Word × Nat)} {bs : Branch}
  {S : StepPoint} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program creates an empty vector and loads the height of the last common block `f`. -/
theorem leads_stepFirst (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (fork : bs.path[a - 1]? = some f)
    (state : Undoing p lib H W K A cell c r m k V R ts x y t a S u heap) (u8 : u 8 = f)
    (next : ∀ q out, q 26 = BitVec.ofNat 64 (a - 1) →
      Climbing p lib H W K A fits cell r m k V R ts x y t bs a a
        (c * (1 + (V.active.length - a))) 0#64 0 [] S q out →
      Leads p lib ⟨coreRV64ActivateStepBase + 354#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 1168#64, u, heap⟩ post := by
  obtain ⟨here, ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, ⟨z, slot20, slot48, slot18⟩, stage, valid,
    steady, blocks, active, alike, cost⟩ := state
  have stack := entry.stack
  have ⟨host, _⟩ := here.saved
  have keep := host.keep
  obtain ⟨given, height, small⟩ := path_entry (path.branch.frozen here.run.later) fork
  have shown := given.shown
  have form := (height_form small).1
  have live : f ≠ 0#64 := host.live (by region)
  have known : (f, 152) ∈ nodeParts K S.view S.rest := by
    simp [path.known f (List.mem_of_getElem? fork)]
  have gap : Apart (r 2 - 432#64, 128) (f, 152) :=
    (here.run.gap (q := slotPart r) (by simp) (.tail _ (List.mem_append_right _ known))).symm
  have code' := (entry.act.frozen here.run.later) .activateStep
  rv_run code' 328
  rv_run code' 354
  rw [form]
  refine leads_pause (known := fun out => Changes [slotPart r] heap out ∧
    (readLE out (r 2 - 432#64) 8 = r 2 - 344#64 ∧ readLE out (r 2 - 424#64) 8 = t + 40#64) ∧
      StepVars r z out ∧ readLE out (r 2 - 328#64) 8 = 0#64 ∧ readLE out (r 2 - 320#64) 8 = 0#64 ∧
        readLE out (r 2 - 312#64) 8 = 0#64) ⟨by region, ⟨by rv_fact, by rv_fact⟩,
          ⟨by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact, by rv_fact, by rv_fact⟩
            fun out ⟨step, fixed, vars, first, last, edge⟩ => ?_
  have here' := here.stored stack step (List.forall_mem_singleton.mpr .refl)
  have object : Part (r 2 - 328#64, 24) (slotPart r) := by region
  have nothing : Apart (r 2 - 328#64, 24) (0#64, 0) := fun x _ hit => absurd hit (Nat.not_lt_zero _)
  have empty : Owned p.readable p.writable 8 (0#64, 0) :=
    ⟨⟨by decide, by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩, by decide,
      fun i lt => absurd lt (Nat.not_lt_zero i)⟩
  have end' : readLE out (r 2 - 328#64 + 8#64) 8 =
      0#64 + BitVec.ofNat 64 (8 * ([] : List Word).length) := by
    rw [List.length_nil]
    rv_fact
  refine next _ out (by rv_fact) ⟨⟨here', ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, fixed, ⟨z, vars⟩,
      ⟨by region, used_part (here'.run.own (slotPart r) (by simp)).1 object, first, end',
        by rv_fact, Nat.le_refl 0, by decide, empty, .inl ⟨rfl, rfl⟩, nothing, fun i e item => ?_⟩,
          blocks, cost, steady⟩, ⟨0, stage, Nat.zero_le _⟩, valid,
            .start (active.trans path.common.same) path.common.right alike⟩
  simp at item

end BtcLean.Impl.ISA.RV64.Chain
