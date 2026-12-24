import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthRequest
import BtcLean.Impl.ISA.RV64.VerifyScriptImage

/-!
  # The RV64 script capacity frame

  The growth routine starts from inline storage on its only call.
  The new capacity exceeds the inline limit even at the first length.

  Checked claims:
  * The seven saved words are disjoint from the caller.
  * The decoded prologue reads the real count and takes the growth branch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable {cap : Nat}

/-- The capacity change saves the same words as insertion, in a
different order. It reuses the nested 64-byte frame. -/
def growthSave (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (insertFrame + 24) (r 19)
  let m := store64 m (insertFrame + 8) 0xc0ffee
  let m := store64 m (insertFrame + 48) (r 8)
  let m := store64 m (insertFrame + 32) (r 18)
  let m := store64 m (insertFrame + 56) (r 1)
  let m := store64 m (insertFrame + 40) (r 9)
  store64 m (insertFrame + 16) (r 20)

/-- Each saved register and the guard occupies its expected frame slot. -/
theorem growthSave_words (m : Memory) (r : Nat → Word) :
    InsertSaved r (growthSave m r) := by
  simp (disch := decide) only [InsertSaved, growthSave, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

/-- The save touches only the callee's private frame. -/
theorem growthSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (growthSave m r) insertFrame 64 := by
  unfold growthSave
  iterate 7
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The stack, script object, live guard pointer and upper registers
survive until the common capacity epilogue. -/
def GrowthLive (r q : Nat → Word) : Prop :=
  q 2 = insertFrame ∧ q 8 = pushObject ∧ q 19 = 0x6028 ∧
    ∀ j, j ∈ [3, 4, 21, 22, 23, 24, 25, 26, 27] → q j = r j

/-- With a larger requested capacity the prologue saves its caller,
loads the inline count and takes the growth branch. -/
theorem saveGrowth
    (mapped : Text.Mapped coreRV64PrevectorChangeBase coreRV64PrevectorChange m)
    (ex : TextAccess permissions coreRV64PrevectorChangeBase coreRV64PrevectorChange.size)
    (top : r 2 = builderFrame) (dst : r 10 = pushObject) (capacity : r 11 = word cap)
    (lo : 43 ≤ cap) (hi : cap ≤ 784)
    (count : readLE m (pushObject + 28) 4 = word width) (few : width ≤ 3)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64PrevectorChangeBase, r, m⟩ (fun t =>
      t.pc = coreRV64PrevectorChangeBase + 74 ∧ GrowthLive r t.regs ∧
      t.regs 11 = word cap ∧ t.regs 15 = 28 ∧ t.regs 18 = word width ∧
      t.mem = growthSave m r) := by
  rv_window mapped ex
  rv_stores mapped ex as initial with [top]
  change readLE m (coreRV64PrevectorChangeBase + 11452010#64) 8 = 0x6028 at cell
  have ext : DisjointRead (builderFrame + (-64 + 24)) 8
      (coreRV64PrevectorChangeBase + 11452010#64) 8 := away (by decide)
  erw [ext.read_store, cell]
  refine ⟨access (by decide), access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores initial ex as saved with [top]
  rw [dst]
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, count]
  have size : (word cap).toNat = cap := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Tokenizer.extend_small (by omega : width < 2 ^ 31), capacity, size]
  have small : (28 : Word).toNat = 28 := rfl
  rw [small, ite_eq_left (by simp; omega)]
  refine ⟨_, .refl, rfl, ⟨rfl, rfl, rfl, ?_⟩, capacity, rfl, rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
