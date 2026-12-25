import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.RV64.SchnorrHashStage
import BtcLean.Impl.ISA.RV64.WitnessHashFields

/-!
  # The stack frame of RV64 CheckSchnorrSignature

  The function keeps 208 bytes of locals and saved registers above its
  stack pointer. Then it tests the length of the signature.

  Checked claims:
  * The prologue writes only the 208 bytes of the frame, and every saved
    value can be read back from its slot.
  * With a Taproot version and a key of 32 bytes the function goes on at a
    block that depends on the length of the signature.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Eval.WitnessHash (below saved_all)
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)

set_option maxRecDepth 65536

/-- The linked address of CheckSchnorrSignature. -/
abbrev here : Word := coreRV64CheckSchnorrSignatureBase

/-- CheckSchnorrSignature with its 208-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64CheckSchnorrSignature
  size := 4304

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 168#64) (r 19)
  let m := storeLE 8 m (sp + 152#64) (r 21)
  let m := storeLE 8 m (sp + 200#64) (r 1)
  let m := storeLE 8 m (sp + 192#64) (r 8)
  let m := storeLE 8 m (sp + 184#64) (r 9)
  let m := storeLE 8 m (sp + 176#64) (r 18)
  let m := storeLE 8 m (sp + 160#64) (r 20)
  let m := storeLE 8 m (sp + 144#64) (r 22)
  let m := storeLE 8 m (sp + 136#64) (r 23)
  let m := storeLE 8 m (sp + 16#64) (r 11)
  let m := storeLE 8 m (sp + 24#64) (r 12)
  let m := storeLE 8 m (sp + 0#64) (r 13)
  let m := storeLE 8 m (sp + 8#64) (r 14)
  storeLE 8 m (sp + 120#64) guard

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(136#64, 23), (144#64, 22), (152#64, 21), (160#64, 20), (168#64, 19), (176#64, 18),
    (184#64, 9), (192#64, 8), (200#64, 1)]

/-- The slot of the stack guard. -/
abbrev own : Word := 120#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

/-- The live registers after the prologue. -/
def live (g : Nat → Word) (cell : Word) : Nat → Word :=
  fun j => if j = 8 then g 10 else if j = 9 then g 16 else if j = 18 then g 17
    else if j = 19 then g 15 else if j = 20 then g 11 else if j = 21 then cell else g j

variable {p : Permissions} {sp cell : Word} {m : Memory} {r : Nat → Word}

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 208)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 208)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 208) :
      Changes (spots sp [(0#64, 208)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 208)) (by simp) fit b v)
  unfold framed
  iterate 14
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, DisjointRead.read_field,
      Scan.read_eight, List.not_mem_nil, false_implies, implies_true, and_self]
  · exact Scan.read_eight _ _ _

/-- A frame store leaves a caller word unchanged. -/
private theorem skip {a : Word} {k : Nat} (h : Foreign routine p sp a k) {heap : Memory}
    {o v : Word} (fit : (o - below.1).toNat + 8 ≤ 4304) :
    readLE (storeLE 8 heap (sp + o) v) a k = readLE heap a k := by
  have clear := h.2.clear (os := [(o, 8)]) (by simpa [StackBlock.Within] using fit)
  exact DisjointRead.read_store (clear (sp + o, 8) (by simp [spots])) heap v

/-- The block for each length of a signature. -/
def branch (len : Word) : Word := if len = 64 then 260#64 else if len = 65 then 138#64 else 88#64

/-- The prologue and the tests of the version and of both lengths. -/
theorem enter (env : Env routine p sp m) (top : r 2 = sp + 208#64) (leaf : Bool)
    (version : r 15 = if leaf then 3 else 2) (size : r 14 = 32)
    (got : Foreign routine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign routine p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      t.pc = here + branch (r 12) ∧ t.mem = framed m sp (readLE m cell 8) r ∧
      t.regs 2 = sp ∧ (∀ j ∈ saved, t.regs j = live r cell j) ∧
      t.regs 13 = r 13 ∧ t.regs 17 = r 17) := by
  have code : Mapped here coreRV64CheckSchnorrSignature m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign routine p sp (here + 7030038#64) 8 := got
  replace link : readLE m (here + 7030038#64) 8 = cell := link
  rv_window code ex
  rv_store env code ex here coreRV64CheckSchnorrSignature with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  rv_store env code ex here coreRV64CheckSchnorrSignature with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip guarded]
  refine ⟨⟨round, guarded.1⟩, ?_⟩
  rv_store env code ex here coreRV64CheckSchnorrSignature with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have small : (BitVec.signExtend 64 (BitVec.truncate 32 (r 15 + -2))).toNat ≤ 1 := by
    rw [version]
    cases leaf <;> decide
  have pass : ¬(BitVec.toNat (1 : Word) <
      (BitVec.signExtend 64 (BitVec.truncate 32 (r 15 + -2))).toNat) :=
    Nat.not_lt.mpr small
  simp only [pass, decide_false, Bool.false_eq_true, ↓reduceIte]
  clear pass small
  rv_window code ex
  have full : (r 14 != 32) = false := by rw [size]; decide
  simp only [full, Bool.false_eq_true, ↓reduceIte]
  rv_window code ex
  by_cases a : r 12 = 64
  · have hit : (r 12 == 64) = true := by simp [a]
    have to_ : branch (r 12) = 260#64 := by simp [branch, a]
    simp only [hit, ↓reduceIte, to_]
    refine ⟨_, .refl, rfl, rfl, shape, saved_all.mpr ?_, rfl, rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have miss : (r 12 == 64) = false := by simpa using a
    simp only [miss, Bool.false_eq_true, ↓reduceIte]
    rv_window code ex
    by_cases b : r 12 = 65
    · have hit : (r 12 == 65) = true := by simp [b]
      have to_ : branch (r 12) = 138#64 := by simp [branch, b]
      simp only [hit, ↓reduceIte, to_]
      refine ⟨_, .refl, rfl, rfl, shape, saved_all.mpr ?_, rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have miss : (r 12 == 65) = false := by simpa using b
      have to_ : branch (r 12) = 88#64 := by
        unfold branch
        rw [ite_eq_right a, ite_eq_right b]
      simp only [miss, Bool.false_eq_true, ↓reduceIte, to_]
      refine ⟨_, .refl, rfl, rfl, shape, saved_all.mpr ?_, rfl, rfl⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CheckSchnorr
