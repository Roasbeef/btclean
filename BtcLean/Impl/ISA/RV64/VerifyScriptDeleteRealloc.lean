import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteMalloc

/-!
  # Growing a result that is already on the heap

  When the pending bytes exceed the stored capacity, the scan asks
  realloc for half as much again as the new size. The buffer keeps its
  old bytes, and the object keeps its tagged size until the copy.

  Checked claims:
  * The request names the old buffer and the new size plus half of it.
  * The object finally names the returned buffer and its new capacity.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame DeleteLive codeCount read_storeWord)
open scoped KeyHash

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {size idx len n removed cap total : Nat}
  {kept : List UInt8} {s t : State}

/-- The scan has asked realloc for a larger buffer. -/
def AtRealloc (r : Nat → Word) (m : Memory) (size idx len n removed : Nat) (t : State) : Prop :=
  t.pc = reallocEntry ∧ t.regs 1 = coreRV64FindAndDeleteBase + 432 ∧
    t.regs 10 = resultBuffer ∧ t.regs 11 = word (grown (len + n)) ∧
    Pending r t.regs size idx n removed ∧ t.regs 9 = word (grown (len + n)) ∧
    readLE t.mem (deleteFrame + 16) 8 = word len ∧ Framed m t.mem (deleteFrame + 16) 16

set_option maxHeartbeats 800000 in
-- Decode the checked block up to the linked realloc entry.
/-- The scan compares the new size with the stored capacity and calls realloc. -/
theorem askRealloc
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Regs r q size idx len removed) (next : q 27 = codeAt size (idx + n))
    (ptr : readLE m resultObject 8 = resultBuffer)
    (room : readLE m (deleteFrame + 80) 4 = word cap)
    (large : 28 < len) (full : cap < len + n) (bound : len + n ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 316, q, m⟩
      (AtRealloc r m size idx len n removed) := by
  obtain ⟨cursors, old⟩ := regs
  have held := cursors
  obtain ⟨⟨top, _⟩, pos, _, cap28, _⟩ := held
  rw [codeCount, ite_eq_right (by omega)] at old
  change readLE m (deleteFrame + 72) 8 = _ at ptr
  have size' : grown (len + n) < 2 ^ 31 := by unfold grown; omega
  have over : 28 < grown (len + n) := by unfold grown; omega
  rv_window mapped ex
  rw [top, ptr, room, pos, next, codeAt_sub, old, unbias (by omega), word_add,
    Tokenizer.extend_small (by omega : cap < 2 ^ 31),
    Tokenizer.extend_small (by omega : len + n < 2 ^ 31), word_toNat (by omega),
    word_toNat (by omega), ite_eq_left (by simp; omega)]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_window mapped ex
  rw [BitVec.add_comm _ (word (len + n)), grown_word bound, Tokenizer.extend_small size',
    word_toNat (by omega), cap28, show (28 : Word).toNat = 28 from rfl,
    ite_eq_right (by simp; omega)]
  rv_window mapped ex
  rv_stores mapped ex as saved with [top]
  rw [word_low (by omega), Tokenizer.extend_small (by omega : n < 2 ^ 31),
    Tokenizer.extend_small (by omega : len < 2 ^ 31)]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ⟨?_, rfl, rfl, next⟩, rfl, ?_, ?_⟩
  · simpa (config := { decide := true }) only [Cursors, DeleteLive, put_apply, ↓reduceIte]
      using cursors
  · exact readLE_store64 _ _ _
  exact frameStore (off := 0) (by decide) (by decide) fun _ _ _ => rfl

set_option maxHeartbeats 800000 in
-- Decode two stores of different widths.
/-- A non-null reply replaces the pointer and the capacity. -/
theorem adoptGrowth
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Pending r q size idx n removed) (ptr : q 10 = resultBuffer) (wide : q 9 = word cap)
    (used : readLE m (deleteFrame + 16) 8 = word len) (large : 28 < len)
    (bound : cap ≤ 15000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 432, q, m⟩ (fun t =>
      AtShift r size idx len n removed t ∧ readLE t.mem resultObject 8 = resultBuffer ∧
      readLE t.mem (deleteFrame + 80) 4 = word cap ∧ Framed m t.mem resultObject 12) := by
  obtain ⟨cursors, count, low, next⟩ := regs
  have top := cursors.1.1
  rv_window mapped ex
  rv_stores mapped ex as moved with [top]
  rw [top, ptr, show readLE (storeLE 8 m (deleteFrame + 72) resultBuffer) (deleteFrame + 16) 8 =
    word len from (DisjointRead.read_field m deleteFrame 72 16 resultBuffer 8 8 (by decide)).trans
      used,
    ite_eq_right (by decide)]
  refine ⟨access (by decide), ?_⟩
  rw [ptr] at moved
  rv_window moved ex
  rv_stores moved ex as stored with [top, wide]
  rv_window stored ex
  rw [low, ptr]
  have at' : resultData (len + n) = resultBuffer := ite_eq_right (by omega)
  refine ⟨_, .refl, ⟨rfl, ?_, ?_, ?_, rfl, count, low, next⟩, ?_, ?_, ?_⟩
  · simpa (config := { decide := true }) only [Cursors, DeleteLive, put_apply, ↓reduceIte]
      using cursors
  · rw [at']; rfl
  · rw [at', BitVec.add_assoc]; rfl
  · change readLE _ (deleteFrame + 72) 8 = _
    simp (disch := decide) only [DisjointRead.read_field]
    exact readLE_store64 _ _ _
  · exact read_storeWord _ _ (by omega)
  exact frameStore (off := 8) (by decide) (by decide)
    (frameStore (off := 0) (by decide) (by decide) fun _ _ _ => rfl)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
