import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.CoreTapSeed
import BtcLean.Impl.ISA.RV64.HasherCall
import BtcLean.Impl.ISA.RV64.HasherKept

/-!
  # The frame of RV64 ComputeTaprootMerkleRoot

  The prologue saves the callee-saved registers, the stack guard and the
  pointer to the control block. The three tests of its length pass, so no
  assertion fails.

  Checked claims:
  * The prologue writes only the frame.
  * The registers and the guard are in their slots afterwards.
  * Execution reaches the copy of the leaf hash.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapRoot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open scoped CoreTap
open CoreTap (skip)
open Eval.WitnessHash (below saved_all)
open Hasher
open StackBlock (spots spotStore)
open CoreSha (saved)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- The linked address of ComputeTaprootMerkleRoot. -/
abbrev here : Word := coreRV64ComputeTaprootMerkleRootBase

/-- ComputeTaprootMerkleRoot with its 144-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64ComputeTaprootMerkleRoot
  size := 4240

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 96#64) (r 20)
  let m := storeLE 8 m (sp + 88#64) guard
  let m := storeLE 8 m (sp + 136#64) (r 1)
  let m := storeLE 8 m (sp + 128#64) (r 8)
  let m := storeLE 8 m (sp + 120#64) (r 9)
  let m := storeLE 8 m (sp + 112#64) (r 18)
  let m := storeLE 8 m (sp + 104#64) (r 19)
  storeLE 8 m (sp + 32#64) (r 11)

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(96#64, 20), (104#64, 19), (112#64, 18), (120#64, 9), (128#64, 8), (136#64, 1)]

/-- The slot of the stack guard. -/
abbrev own : Word := 88#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

/-- The live registers after the prologue. -/
def early (g : Nat → Word) (cell levels : Word) : Nat → Word :=
  fun j => if j = 9 then levels else if j = 18 then g 10 else if j = 20 then cell else g j

variable {p : Permissions} {sp cell : Word} {m : Memory} {r : Nat → Word} {k : Nat}

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 144)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 144)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 144) :
      Changes (spots sp [(0#64, 144)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 144)) (by simp) fit b v)
  unfold framed
  iterate 8
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, DisjointRead.read_field,
      Scan.read_eight, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp (disch := decide) only [framed, DisjointRead.read_field, Scan.read_eight]

/-- The pointer to the control block is in its slot. -/
theorem framed_control (m : Memory) (sp guard : Word) (r : Nat → Word) :
    readLE (framed m sp guard r) (sp + 32#64) 8 = r 11 := Scan.read_eight _ _ _

/-- The prologue and the three tests of the length. The leaf hash is passed
to memcpy. -/
theorem enter (env : Env routine p sp m) (top : r 2 = sp + 144#64) (len : r 12 = word (33 + 32 * k))
    (small : k ≤ 128)
    (got : Foreign routine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guarded : Foreign routine p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      Call routine .copy sp (early r cell (word k)) (framed m sp (readLE m cell 8) r)
        (r 10) 80#64 t ∧ t.regs 11 = r 13 ∧ t.regs 12 = 32#64) := by
  have code : Mapped here coreRV64ComputeTaprootMerkleRoot m := env.text.1
  have ex := env.text.2
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign routine p sp (here + 7062728#64) 8 := got
  replace link : readLE m (here + 7062728#64) 8 = cell := link
  rv_window code ex
  rv_store env code ex here coreRV64ComputeTaprootMerkleRoot with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  simp (disch := decide) only [skip guarded]
  refine ⟨⟨round, guarded.1⟩, ?_⟩
  rv_store env code ex here coreRV64ComputeTaprootMerkleRoot with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have size : (r 12).toNat = 33 + 32 * k := by
    rw [len, word, BitVec.toNat_ofNat]
    omega
  have low : ¬(r 12).toNat ≤ BitVec.toNat (32 : Word) := by
    change ¬(r 12).toNat ≤ 32
    omega
  simp only [low, decide_false, Bool.false_eq_true, ↓reduceIte]
  rv_window code ex
  have high : ¬(4129#64).toNat < (r 12).toNat := by
    change ¬4129 < (r 12).toNat
    omega
  simp only [high, decide_false, Bool.false_eq_true, ↓reduceIte]
  rv_window code ex
  have rest : r 12 + -33 = word (32 * k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, size, word, BitVec.toNat_ofNat]
    change (33 + 32 * k + 18446744073709551583) % 2 ^ 64 = _
    omega
  have whole : (word (32 * k) &&& 31 != 0) = false := by
    have : word (32 * k) = word k <<< 5 := by
      rw [word, word, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm, BitVec.ofNat_mul]
      rfl
    rw [this]
    bv_decide
  have count : word (32 * k) >>> 5 = word k := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [rest, whole, Bool.false_eq_true, ↓reduceIte]
  rv_window code ex
  simp only [count]
  refine ⟨_, .refl, ⟨by dsimp only; decide, rfl, shape, rfl, rfl, saved_all.mpr ?_⟩, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreTapRoot
