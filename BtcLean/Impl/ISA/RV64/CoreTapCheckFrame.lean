import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.XOnlyLibrary

/-!
  # The frame of RV64 XOnlyPubKey::CheckTapTweak

  The prologue saves the callee-saved registers and the stack guard. It then
  calls the parser with the internal key and a local object.

  Checked claims:
  * The prologue writes only the frame.
  * The registers and the guard are in their slots afterwards.
  * The prologue calls the parser with the internal key.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Eval.WitnessHash (below saved_all)
open scoped CoreTap
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)
open CoreTap (skip)

set_option maxRecDepth 65536

/-- The linked address of XOnlyPubKey::CheckTapTweak. -/
abbrev here : Word := coreRV64XOnlyCheckTapTweakBase

/-- The method with its 192-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64XOnlyCheckTapTweak
  size := 4288

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 136#64) (r 21)
  let m := storeLE 8 m (sp + 144#64) (r 20)
  let m := storeLE 8 m (sp + 152#64) (r 19)
  let m := storeLE 8 m (sp + 128#64) (r 22)
  let m := storeLE 8 m (sp + 176#64) (r 8)
  let m := storeLE 8 m (sp + 160#64) (r 18)
  let m := storeLE 8 m (sp + 104#64) guard
  let m := storeLE 8 m (sp + 168#64) (r 9)
  let m := storeLE 8 m (sp + 184#64) (r 1)
  storeLE 8 m (sp + 120#64) (r 23)

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(120#64, 23), (128#64, 22), (136#64, 21), (144#64, 20), (152#64, 19), (160#64, 18),
    (168#64, 9), (176#64, 8), (184#64, 1)]

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table 104#64

/-- The live registers of the method after the prologue. -/
def live (g : Nat → Word) (sp cell : Word) : Nat → Word :=
  fun j => if j = 8 then g 11 else if j = 9 then g 13 else if j = 18 then g 12
    else if j = 19 then cell else if j = 20 then g 10
    else if j = 21 then coreRV64SecpContextSlotBase else if j = 22 then sp + 40#64 else g j

variable {p : Permissions} {sp cell : Word} {m : Memory} {r : Nat → Word}

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 192)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 192)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 192) :
      Changes (spots sp [(0#64, 192)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 192)) (by simp) fit b v)
  unfold framed
  iterate 10
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed,
      DisjointRead.read_field, Scan.read_eight, List.not_mem_nil, false_implies, implies_true,
      and_self]
  · simp (disch := decide) only [framed, DisjointRead.read_field, Scan.read_eight]

/-- The prologue and the call of the parser. -/
theorem parseSite (env : Env routine p sp m) (top : r 2 = sp + 192#64)
    (got : Foreign routine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign routine p sp cell 8) (round : cell.toNat % 8 = 0)
    (ctxGot : Foreign routine p sp coreRV64SecpContextGOTBase 8)
    (ctxLink : readLE m coreRV64SecpContextGOTBase 8 = coreRV64SecpContextSlotBase)
    (slot : Foreign routine p sp coreRV64SecpContextSlotBase 8)
    (ctx : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      t.pc = coreRV64SecpXOnlyParseBase ∧ t.mem = framed m sp (readLE m cell 8) r ∧
      t.regs 1 = here + 68#64 ∧ t.regs 2 = sp ∧
      (∀ j ∈ saved, t.regs j = live r sp cell j) ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sp + 40#64 ∧ t.regs 12 = r 11) := by
  have code : Mapped here coreRV64XOnlyCheckTapTweak m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign routine p sp (here + 7069746#64) 8 := got
  replace link : readLE m (here + 7069746#64) 8 = cell := link
  replace ctxGot : Foreign routine p sp (here + 7079826#64) 8 := ctxGot
  replace ctxLink : readLE m (here + 7079826#64) 8 =
    coreRV64SecpContextSlotBase := ctxLink
  rv_window code ex
  rv_store env code ex here coreRV64XOnlyCheckTapTweak with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip ctxGot, ctxLink]
  refine ⟨⟨by decide, ctxGot.1⟩, ?_⟩
  rv_store env code ex here coreRV64XOnlyCheckTapTweak with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip slot, ctx]
  refine ⟨⟨by decide, slot.1⟩, ?_⟩
  rv_store env code ex here coreRV64XOnlyCheckTapTweak with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  rv_store env code ex here coreRV64XOnlyCheckTapTweak with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip guarded]
  refine ⟨⟨round, guarded.1⟩, ?_⟩
  rv_store env code ex here coreRV64XOnlyCheckTapTweak with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, shape, ?_, rfl, rfl, rfl⟩
  exact saved_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTapCheck
