import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.HasherPoint

/-!
  # The frame of RV64 ComputeTapbranchHash

  The prologue saves the callee-saved registers and the stack guard.

  Checked claims:
  * The prologue writes only the frame.
  * The registers and the guard are in their slots afterwards.
  * Execution reaches the copy of the global context.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapBranch

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open scoped CoreTap
open CoreTap (skip)
open Eval.WitnessHash (below saved_all)
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- The linked address of ComputeTapbranchHash. -/
abbrev here : Word := coreRV64ComputeTapbranchHashBase

/-- ComputeTapbranchHash with its 208-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64ComputeTapbranchHash
  size := 4304

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 144#64) (r 22)
  let m := storeLE 8 m (sp + 168#64) (r 19)
  let m := storeLE 8 m (sp + 136#64) guard
  let m := storeLE 8 m (sp + 192#64) (r 8)
  let m := storeLE 8 m (sp + 184#64) (r 9)
  let m := storeLE 8 m (sp + 176#64) (r 18)
  let m := storeLE 8 m (sp + 160#64) (r 20)
  let m := storeLE 8 m (sp + 152#64) (r 21)
  storeLE 8 m (sp + 200#64) (r 1)

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(144#64, 22), (152#64, 21), (160#64, 20), (168#64, 19), (176#64, 18), (184#64, 9),
    (192#64, 8), (200#64, 1)]

/-- The slot of the stack guard. -/
abbrev own : Word := 136#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

/-- The live registers after the prologue. -/
def early (g : Nat → Word) (sp cell : Word) : Nat → Word :=
  fun j => if j = 9 then g 14 else if j = 19 then sp + 32#64 else if j = 22 then cell else g j

variable {p : Permissions} {sp cell : Word} {m : Memory} {r : Nat → Word}

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 208)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 208)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 208) :
      Changes (spots sp [(0#64, 208)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 208)) (by simp) fit b v)
  unfold framed
  iterate 9
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, DisjointRead.read_field,
      Scan.read_eight, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp (disch := decide) only [framed, DisjointRead.read_field, Scan.read_eight]

/-- The prologue. -/
theorem enter (env : Env routine p sp m) (top : r 2 = sp + 208#64)
    (got : Foreign routine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign routine p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      t.pc = here + 40#64 ∧ t.mem = framed m sp (readLE m cell 8) r ∧
      t.regs 2 = sp ∧ (∀ j ∈ saved, t.regs j = early r sp cell j) ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13) := by
  have code : Mapped here coreRV64ComputeTapbranchHash m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign routine p sp (here + 7062976#64) 8 := got
  replace link : readLE m (here + 7062976#64) 8 = cell := link
  rv_window code ex
  rv_store env code ex here coreRV64ComputeTapbranchHash with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  rv_store env code ex here coreRV64ComputeTapbranchHash with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip guarded]
  refine ⟨⟨round, guarded.1⟩, ?_⟩
  iterate 6 rv_tap_put env code ex here coreRV64ComputeTapbranchHash with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine Env.put env code (by decide) fun _ => ?_
  refine ⟨_, .refl, rfl, rfl, shape, saved_all.mpr ?_, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTapBranch
