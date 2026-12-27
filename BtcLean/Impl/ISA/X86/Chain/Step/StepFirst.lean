import BtcLean.Impl.ISA.X86.Chain.Step.Climbing
import BtcLean.Impl.ISA.X86.Chain.Step.StepDisconnect
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPath

/-!
  # The start of the connection of blocks in Core's chain activation on x86-64

  Checked claims:
  * `leads_stepFirst`: the program creates an empty vector and loads the height of the last common
    block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs f t x y : Word} {a c k : Nat}
  {r u : Nat → Word} {m heap : Memory} {V : ChainView} {R ts : List (Word × Nat)} {bs : Branch}
  {S : StepPoint} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program creates an empty vector and loads the height of the last common block `f`. -/
theorem leads_stepFirst (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (fork : bs.path[a - 1]? = some f)
    (state : Undoing p lib H W K A fs c r m k V R ts x y t a S u heap) (u8 : u 8 = f)
    (next : ∀ q out, q 26 = BitVec.ofNat 64 (a - 1) →
      Climbing p lib H W K A fits fs r m k V R ts x y t bs a a
        (c * (1 + (V.active.length - a))) 0#64 0 [] S q out →
      Leads p lib ⟨coreAMD64ActivateStepBase + 354#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1168#64, u, g, heap, fs⟩ post := by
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
  have gap : Apart (r 4 - 392#64, 128) (f, 152) :=
    (here.run.gap (q := slotPart r) (by simp) (.tail _ (List.mem_append_right _ known))).symm
  have code' := (entry.act.frozen here.run.later) .activateStep
  x_run code' 328
  x_run code' 354
  rw [form]
  refine leads_pause (known := fun out => Changes [slotPart r] heap out ∧
    (readLE out (r 4 - 392#64) 8 = r 4 - 296#64 ∧ readLE out (r 4 - 384#64) 8 = t + 40#64) ∧
      StepVars r z out ∧ readLE out (r 4 - 280#64) 8 = 0#64 ∧ readLE out (r 4 - 272#64) 8 = 0#64 ∧
        readLE out (r 4 - 264#64) 8 = 0#64) ⟨by region, ⟨by x_fact, by x_fact⟩,
          ⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, by x_fact⟩
            fun out ⟨step, fixed, vars, first, last, edge⟩ => ?_
  have here' := here.stored stack step (List.forall_mem_singleton.mpr .refl)
  have object : Part (r 4 - 280#64, 24) (slotPart r) := by region
  have nothing : Apart (r 4 - 280#64, 24) (0#64, 0) := fun x _ hit => absurd hit (Nat.not_lt_zero _)
  have empty : Owned (reads p) (writes p) 8 (0#64, 0) :=
    ⟨⟨by decide, by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩, by decide,
      fun i lt => absurd lt (Nat.not_lt_zero i)⟩
  have end' : readLE out (r 4 - 280#64 + 8#64) 8 =
      0#64 + BitVec.ofNat 64 (8 * ([] : List Word).length) := by
    rw [List.length_nil]
    x_fact
  refine next _ out (by x_fact) ⟨⟨here', ⟨by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact, by x_fact, by x_keeps⟩, fixed, ⟨z, vars⟩,
      ⟨by region, used_part (here'.run.own (slotPart r) (by simp)).1 object, first, end',
        by x_fact, Nat.le_refl 0, by decide, empty, .inl ⟨rfl, rfl⟩, nothing, fun i e item => ?_⟩,
          blocks, cost, steady⟩, stage, valid, .start (active.trans path.common.same)
            path.common.right alike⟩
  simp at item

end BtcLean.Impl.ISA.X86.Chain
