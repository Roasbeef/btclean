import BtcLean.Impl.ISA.RV64.Chain.Step.StepPath
import BtcLean.Impl.ISA.X86.Chain.Step.Climbing
import BtcLean.Impl.ISA.X86.Chain.Step.StepDisconnect

/-!
  # The start of the connection of blocks in Core's chain activation on x86-64

  Checked claims:
  * `level_word`: a register of 32 bits has room for a height.
  * `leads_stepFirst`: the program creates an empty vector and loads the height of the last common
    block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs b t x y : Word} {a c k : Nat}
  {r u : Nat → Word} {g : Flags} {m heap : Memory} {V : ChainView} {R ts : List (Word × Nat)}
  {bs : Branch}
  {S : StepPoint} {post : State → Prop}

/-- A register of 32 bits has room for a height. -/
theorem level_word {n : Nat} (small : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The program creates an empty vector and loads the height of the last common block `b`. -/
theorem leads_stepFirst (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (fork : bs.path[a - 1]? = some b)
    (state : Undoing p lib H W K A fs c r m k V R ts x y t a S u heap) (u3 : u 3 = b)
    (next : ∀ q g out, q 14 = BitVec.ofNat 64 (a - 1) →
      Climbing p lib H W K A fits fs r m k V R ts x y t bs a a
        (c * (1 + (V.active.length - a))) 0#64 0 [] S q out →
      Leads p lib ⟨coreAMD64ActivateStepBase + 532#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 496#64, u, g, heap, fs⟩ post := by
  obtain ⟨here, ⟨u4, u5, u15, df⟩, ⟨z, ⟨s1, s2, s3, s4, s5⟩, pool, last⟩, stage, valid,
    steady, blocks, active, alike, cost⟩ := state
  have stack := entry.stack
  have ⟨⟨guard, guardFixed, keep, bytes, null⟩, _⟩ := here.saved
  obtain ⟨given, height, small⟩ := path_entry (path.branch.frozen here.run.later) fork
  have shown : Shown (reads p) 8 (b, 28) := given.shown
  have live : b ≠ 0#64 := entry.host.live (by region)
  have known : (b, 152) ∈ nodeParts K S.view S.rest := by
    simp [path.known b (List.mem_of_getElem? fork)]
  have gap : Apart (r 4 - 392#64, 144) (b, 152) :=
    (here.run.gap (q := slotPart r) (by simp) (.tail _ (List.mem_append_right _ known))).symm
  have code' := (entry.act.frozen here.run.later) .activateStep
  x_run code' 528 532
  rw [ite_eq_right live]
  x_run code' 532
  refine leads_pause (known := fun out => Changes [(r 4 - 280#64, 24)] heap out ∧
    StepVars A r z out ∧ readLE out (r 4 - 280#64) 8 = 0#64 ∧ readLE out (r 4 - 272#64) 8 = 0#64 ∧
        readLE out (r 4 - 264#64) 8 = 0#64) ⟨by region, ⟨⟨by x_fact, by x_fact, by x_fact,
          by x_fact, by x_fact⟩, by x_fact, by x_fact⟩, by x_fact, by x_fact, by x_fact⟩
            fun out ⟨step, vars, first, last, edge⟩ => ?_
  have object : Part (r 4 - 280#64, 24) (slotPart r) := by region
  have here' := here.stored stack step (List.forall_mem_singleton.mpr (.inl object))
  have nothing : Apart (r 4 - 280#64, 24) (0#64, 0) := fun x _ hit => absurd hit (Nat.not_lt_zero _)
  have empty : Owned (reads p) (writes p) 8 (0#64, 0) :=
    ⟨⟨by decide, by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩, by decide,
      fun i lt => absurd lt (Nat.not_lt_zero i)⟩
  have end' : readLE out (r 4 - 280#64 + 8#64) 8 =
      0#64 + BitVec.ofNat 64 (8 * ([] : List Word).length) := by
    rw [List.length_nil]
    x_fact
  refine next _ _ out (by x_fact; exact level_word small) ⟨⟨here',
    ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, ⟨z, vars⟩,
      ⟨(by region : Owned (reads p) (writes p) 8 _),
        used_part (here'.run.own (slotPart r) (by simp)).1 object, first, end',
        by x_fact, Nat.le_refl 0, by decide, empty, .inl ⟨rfl, rfl⟩, nothing, fun i e item => ?_⟩,
          blocks, cost, steady⟩, ⟨0, stage, Nat.zero_le _⟩, valid, .start (active.trans
              path.common.same)
            path.common.right alike⟩
  simp at item

end BtcLean.Impl.ISA.X86.Chain
