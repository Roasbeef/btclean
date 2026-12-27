import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.HasherPoint
import BtcLean.Impl.ISA.SignatureCacheImages

/-!
  # The frame of RV64 ComputeEntrySchnorr

  SignatureCache::ComputeEntrySchnorr hashes the signature hash, the key and the
  signature after the salt of the cache. The prologue saves the callee-saved
  registers, the span of the signature and the stack guard.

  Checked claims:
  * The prologue writes only the frame.
  * The registers and the guard are in their slots afterwards.
  * Execution reaches the copy of the salted context.
-/

namespace BtcLean.Impl.ISA.RV64.CacheSchnorr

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

/-- The linked address of ComputeEntrySchnorr. -/
abbrev here : Word := coreRV64ComputeEntrySchnorrBase

/-- ComputeEntrySchnorr with its 160-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64ComputeEntrySchnorr
  size := 4256

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 128#64) (r 18)
  let m := storeLE 8 m (sp + 144#64) (r 8)
  let m := storeLE 8 m (sp + 136#64) (r 9)
  let m := storeLE 8 m (sp + 0#64) (r 13)
  let m := storeLE 8 m (sp + 8#64) (r 14)
  let m := storeLE 8 m (sp + 152#64) (r 1)
  storeLE 8 m (sp + 120#64) guard

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(128#64, 18), (136#64, 9), (144#64, 8), (152#64, 1)]

/-- The slot of the stack guard. -/
abbrev own : Word := 120#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

/-- The live registers after the prologue. -/
def live (g : Nat → Word) (cell : Word) : Nat → Word :=
  fun j => if j = 8 then g 11 else if j = 9 then g 15 else if j = 18 then cell else g j

variable {p : Permissions} {sp cell : Word} {m : Memory} {r : Nat → Word}

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 160)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 160)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 160) :
      Changes (spots sp [(0#64, 160)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 160)) (by simp) fit b v)
  unfold framed
  iterate 7
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, DisjointRead.read_field,
      Scan.read_eight, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp only [framed, Scan.read_eight]

/-- The span of the signature is at the start of the frame. -/
theorem framed_span (m : Memory) (sp guard : Word) (r : Nat → Word) :
    readLE (framed m sp guard r) (sp + 0#64) 8 = r 13 ∧
      readLE (framed m sp guard r) (sp + 8#64) 8 = r 14 := by
  constructor <;>
    simp (disch := decide) only [framed, DisjointRead.read_field, Scan.read_eight]

/-- The prologue. -/
theorem enter (env : Env routine p sp m) (top : r 2 = sp + 160#64)
    (got : Foreign routine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign routine p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      t.pc = here + 42#64 ∧ t.mem = framed m sp (readLE m cell 8) r ∧
      t.regs 2 = sp ∧ (∀ j ∈ saved, t.regs j = live r cell j) ∧
      t.regs 10 = sp + 16#64 ∧ t.regs 11 = r 12 ∧ t.regs 14 = r 10 + 104#64 ∧
      t.regs 16 = r 10) := by
  have code : Mapped here coreRV64ComputeEntrySchnorr m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign routine p sp (here + 10011044#64) 8 := got
  replace link : readLE m (here + 10011044#64) 8 = cell := link
  rv_window code ex
  rv_store env code ex here coreRV64ComputeEntrySchnorr with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  iterate 5 rv_tap_put env code ex here coreRV64ComputeEntrySchnorr with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip guarded]
  refine ⟨⟨round, guarded.1⟩, ?_⟩
  refine Env.put env code (by decide) fun _ => ?_
  refine ⟨_, .refl, rfl, rfl, shape, saved_all.mpr ?_, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CacheSchnorr
