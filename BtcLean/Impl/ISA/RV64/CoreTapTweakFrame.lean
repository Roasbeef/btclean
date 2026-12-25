import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.HasherPoint

/-!
  # The frame of RV64 ComputeTapTweakHash

  The prologue saves the callee-saved registers and the stack guard. The
  call has a merkle root, so the test for a missing root is not taken.

  Checked claims:
  * The prologue writes only the frame.
  * The registers and the guard are in their slots afterwards.
  * Execution reaches the copy of the global context.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapTweak

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CoreTap (skip)
open Eval.WitnessHash (below saved_all)
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- The linked address of ComputeTapTweakHash. -/
abbrev here : Word := coreRV64ComputeTapTweakHashBase

/-- ComputeTapTweakHash with its 272-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64ComputeTapTweakHash
  size := 4368

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 232#64) (r 19)
  let m := storeLE 8 m (sp + 256#64) (r 8)
  let m := storeLE 8 m (sp + 264#64) (r 1)
  let m := storeLE 8 m (sp + 248#64) (r 9)
  let m := storeLE 8 m (sp + 240#64) (r 18)
  storeLE 8 m (sp + 216#64) guard

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(232#64, 19), (240#64, 18), (248#64, 9), (256#64, 8), (264#64, 1)]

/-- The slot of the stack guard. -/
abbrev own : Word := 216#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

/-- The live registers after the prologue. -/
def live (g : Nat → Word) (cell : Word) : Nat → Word :=
  fun j => if j = 8 then g 10 else if j = 19 then cell else g j

variable {p : Permissions} {sp cell : Word} {m : Memory} {r : Nat → Word}

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 272)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 272)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 272) :
      Changes (spots sp [(0#64, 272)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 272)) (by simp) fit b v)
  unfold framed
  iterate 6
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, DisjointRead.read_field,
      Scan.read_eight, List.not_mem_nil, false_implies, implies_true, and_self]
  · exact Scan.read_eight _ _ _

/-- The prologue and the test of the root. -/
theorem enter (env : Env routine p sp m) (top : r 2 = sp + 272#64) (root : r 12 ≠ 0)
    (got : Foreign routine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign routine p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      t.pc = here + 32#64 ∧ t.mem = framed m sp (readLE m cell 8) r ∧
      t.regs 2 = sp ∧ (∀ j ∈ saved, t.regs j = live r cell j) ∧
      t.regs 11 = r 11 ∧ t.regs 12 = r 12) := by
  have code : Mapped here coreRV64ComputeTapTweakHash m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign routine p sp (here + 7070012#64) 8 := got
  replace link : readLE m (here + 7070012#64) 8 = cell := link
  rv_window code ex
  rv_store env code ex here coreRV64ComputeTapTweakHash with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  rv_store env code ex here coreRV64ComputeTapTweakHash with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip guarded]
  refine ⟨⟨round, guarded.1⟩, ?_⟩
  rv_store env code ex here coreRV64ComputeTapTweakHash with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have some : (r 12 == 0) = false := by simpa using root
  simp only [some, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, .refl, rfl, rfl, shape, saved_all.mpr ?_, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTapTweak
