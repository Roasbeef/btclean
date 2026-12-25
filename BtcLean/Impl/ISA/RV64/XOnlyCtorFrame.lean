import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.SchnorrHashStage
import BtcLean.Impl.ISA.RV64.WitnessHashFields
import BtcLean.Impl.ISA.RV64.XOnlyService

/-!
  # The code blocks of the RV64 XOnlyPubKey constructor

  The constructor clears its 32 bytes and copies the span into them. It
  leaves with a jump to memmove, which returns to the caller.

  Checked claims:
  * The prologue calls memset for the object.
  * After the guard check memmove is entered with the caller's registers,
    stack pointer and link.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Eval.WitnessHash (below saved_all)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- The linked address of the constructor. -/
abbrev ctorBase : Word := coreRV64XOnlyPubKeyCtorBase

/-- The constructor with its 80-byte frame. -/
abbrev ctorRoutine : Routine where
  base := ctorBase
  code := coreRV64XOnlyPubKeyCtor
  size := 4176

/-- The frame after the prologue, from the registers at entry. -/
def ctorFramed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 40#64) (r 19)
  let m := storeLE 8 m (sp + 64#64) (r 8)
  let m := storeLE 8 m (sp + 48#64) (r 18)
  let m := storeLE 8 m (sp + 32#64) (r 20)
  let m := storeLE 8 m (sp + 24#64) guard
  let m := storeLE 8 m (sp + 56#64) (r 9)
  storeLE 8 m (sp + 72#64) (r 1)

/-- The slot of each saved register. -/
def ctorTable : List (Word × Nat) :=
  [(32#64, 20), (40#64, 19), (48#64, 18), (56#64, 9), (64#64, 8), (72#64, 1)]

/-- The registers and the guard are in their slots. -/
abbrev CtorKept := Hasher.Kept ctorTable 24#64

/-- The live registers of the constructor after the prologue. -/
def ctorLive (g : Nat → Word) (obj src cell : Word) : Nat → Word :=
  fun j => if j = 8 then 32 else if j = 9 then obj else if j = 18 then src
    else if j = 19 then cell else if j = 20 then 32 else g j

variable {p : Permissions} {sp cell guard obj src : Word} {m : Memory} {r g : Nat → Word}
  {t : State} {rs : List (Word × Nat)}

/-- The prologue writes only the frame. -/
theorem ctorFramed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 80)]) m (ctorFramed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 80)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 80) :
      Changes (spots sp [(0#64, 80)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 80)) (by simp) fit b v)
  unfold ctorFramed
  iterate 7
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem ctorFramed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    CtorKept (ctorFramed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [ctorTable, List.forall_mem_cons, ctorFramed,
      DisjointRead.read_field, Scan.read_eight, List.not_mem_nil, false_implies, implies_true,
      and_self]
  · simp (disch := decide) only [ctorFramed, DisjointRead.read_field, Scan.read_eight]

/-- A frame store leaves a caller word unchanged. -/
private theorem skip {a : Word} {k : Nat} (h : Foreign ctorRoutine p sp a k) {heap : Memory}
    {o v : Word} (fit : (o - below.1).toNat + 8 ≤ 4176) :
    readLE (storeLE 8 heap (sp + o) v) a k = readLE heap a k := by
  have clear := h.2.clear (os := [(o, 8)]) (by simpa [StackBlock.Within] using fit)
  exact DisjointRead.read_store (clear (sp + o, 8) (by simp [spots])) heap v

/-- The prologue and the call of memset. -/
theorem clearSite (env : Env ctorRoutine p sp m) (top : r 2 = sp + 80#64) (len : r 12 = 32)
    (got : Foreign ctorRoutine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign ctorRoutine p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨ctorBase, r, m⟩ (fun t =>
      t.pc = coreRV64MemsetPLTBase ∧ t.mem = ctorFramed m sp (readLE m cell 8) r ∧
      t.regs 1 = ctorBase + 54#64 ∧ t.regs 2 = sp ∧
      (∀ j ∈ saved, t.regs j = ctorLive r (r 10) (r 11) cell j) ∧
      t.regs 10 = r 10 ∧ t.regs 11 = 0 ∧ t.regs 12 = 32) := by
  have code : Mapped ctorBase coreRV64XOnlyPubKeyCtor m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign ctorRoutine p sp (ctorBase + 7070976#64) 8 := got
  replace link : readLE m (ctorBase + 7070976#64) 8 = cell := link
  rv_window code ex
  rv_store env code ex ctorBase coreRV64XOnlyPubKeyCtor with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  rv_store env code ex ctorBase coreRV64XOnlyPubKeyCtor with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip guarded]
  refine ⟨⟨round, guarded.1⟩, ?_⟩
  rv_store env code ex ctorBase coreRV64XOnlyPubKeyCtor with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, shape, ?_, rfl, rfl, rfl⟩
  refine saved_all.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := { decide := true }) only [put_apply, ctorLive, ↓reduceIte, len]

/-- The guard check, the epilogue and the jump to memmove. -/
theorem moveSite (h : Point ctorRoutine sp m rs g 54#64 t) (env : Env ctorRoutine p sp t.mem)
    (held : CtorKept t.mem sp guard r) (live : g = ctorLive r obj src cell)
    (open_ : DataAccess p.readable cell 8) (same : readLE t.mem cell 8 = guard) :
    CheckedArrives p t (fun u => u.pc = coreRV64MemmovePLTBase ∧ u.mem = t.mem ∧
      u.regs 1 = r 1 ∧ u.regs 2 = sp + 80#64 ∧ (∀ j ∈ saved, u.regs j = r j) ∧
      u.regs 10 = obj ∧ u.regs 11 = src ∧ u.regs 12 = 32) := by
  subst live
  obtain ⟨pc, q, mem⟩ := t
  obtain ⟨at_, top, kept, change⟩ := h
  replace at_ : pc = ctorBase + 54#64 := at_
  subst at_
  replace top : q 2 = sp := top
  replace kept : ∀ j ∈ saved, q j = ctorLive r obj src cell j := kept
  have code : Mapped ctorBase coreRV64XOnlyPubKeyCtor mem := env.text.1
  have ex := env.text.2
  have own : readLE mem (sp + 24) 8 = guard := held.guard
  have q8 : q 8 = 32 := kept 8 (by decide)
  have q9 : q 9 = obj := kept 9 (by decide)
  have q18 : q 18 = src := kept 18 (by decide)
  have q19 : q 19 = cell := kept 19 (by decide)
  have q20 : q 20 = 32 := kept 20 (by decide)
  rv_window code ex
  simp (config := { decide := true }) only [q8, q20, ↓reduceIte]
  rv_window code ex
  simp only [top, q19, own, same]
  refine ⟨env.get (by decide), open_, ?_⟩
  simp only [BitVec.xor_self]
  simp (config := { decide := true }) only [↓reduceIte]
  rv_window code ex
  simp only [top]
  iterate 6 refine ⟨env.get (by decide), ?_⟩
  have regs := held.regs
  simp only [ctorTable, List.forall_mem_cons] at regs
  obtain ⟨s4, s3, s2, s1, s0, ra, -⟩ := regs
  have old (j : Nat) (mem : j ∈ saved) (no : j ∉ [8, 9, 18, 19, 20]) : q j = r j := by
    rw [kept j mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
    simp [ctorLive, no]
  refine ⟨_, .refl, by dsimp only; decide, rfl, ra, rfl, saved_all.mpr ?_, q9, q18, rfl⟩
  simp (config := { decide := true }) only [put_apply, ↓reduceIte]
  refine ⟨?_, ?_, s0, s1, s2, s3, s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact old _ (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.XOnly
